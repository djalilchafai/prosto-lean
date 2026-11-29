import ProSto.Brownian.BrownianIntervalHilbert
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Uniform convergence of the Lévy dyadic tent series from standard Gaussian
coefficients, directly by a maximal moment estimate and Borel–Cantelli. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

noncomputable section
namespace ProSto.Brownian

/-- The height-one tent on the k-th cell of the level-j dyadic grid. -/
def levyDyadicTent (j k : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - |2 * ((2 : ℝ)^j * t - k) - 1|)

/-- One level of integrated L²-normalized Haar functions with the original coefficients. -/
def levyDyadicLevel (x : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  (1 / (2 * (Real.sqrt 2)^j)) *
    ∑ k ∈ Finset.range (2^j), levyDyadicTent j k t * x (2^j + k)

/-- The actual L² Haar wavelet, equal to opposite constants on the two half-cells. -/
def levyHaarWavelet (j k : ℕ) : ActualBrownianHilbert :=
  let a : ℝ := k / (2 : ℝ)^j
  let h : ℝ := 1 / (2 * (2 : ℝ)^j)
  (Real.sqrt 2)^j •
    (brownianIntervalVector a (a+h) - brownianIntervalVector (a+h) (a+h+h))

private theorem interval_tent (a h t : ℝ) (hh : 0 ≤ h) :
    max (min t (a+h) - a) 0 - max (min t (a+h+h) - (a+h)) 0 =
      max 0 (h - |t-(a+h)|) := by
  rcases le_total t a with h₁ | h₁
  · rw [min_eq_left (by linarith), min_eq_left (by linarith), abs_of_nonpos (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  rcases le_total t (a+h) with h₂ | h₂
  · rw [min_eq_left h₂, min_eq_left (by linarith), abs_of_nonpos (by linarith),
      max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  rcases le_total t (a+h+h) with h₃ | h₃
  · rw [min_eq_right h₂, min_eq_left h₃, abs_of_nonneg (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [min_eq_right h₂, min_eq_right h₃, abs_of_nonneg (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring

/-- Integration against the actual Brownian time indicator yields the normalized tent.
This identifies the deterministic functions appearing in the random series. -/
theorem levy_haar_indicator_coefficient (j k : ℕ) (t : ℝ) :
    inner ℝ (brownianIntervalVector 0 t) (levyHaarWavelet j k) =
      (1/(2*(Real.sqrt 2)^j))*levyDyadicTent j k t := by
  let A := (2 : ℝ)^j
  let a := (k : ℝ)/A
  let h := 1/(2*A)
  have hA : 0 < A := by dsimp [A]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have hs : (Real.sqrt 2)^j * (Real.sqrt 2)^j = A := by
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  change inner ℝ _ ((Real.sqrt 2)^j • (brownianIntervalVector a (a+h) -
    brownianIntervalVector (a+h) (a+h+h))) = _
  rw [real_inner_smul_right, inner_sub_right, brownianIntervalVector_inner,
    brownianIntervalVector_inner, max_eq_right ha, max_eq_right (add_nonneg ha hh.le),
    interval_tent _ _ _ hh.le]
  have arg : h * (2 * (A*t-k) - 1) = t-(a+h) := by
    dsimp [h, a]
    field_simp
    ring
  have tent : h * levyDyadicTent j k t = max 0 (h - |t-(a+h)|) := by
    unfold levyDyadicTent
    rw [mul_max_of_nonneg _ _ hh.le, mul_zero, mul_sub, mul_one, ← abs_of_pos hh,
      ← abs_mul]
    change max 0 (|h| - |h * (2*(A*t-k)-1)|) = _
    rw [arg, abs_of_pos hh]
  rw [← tent, ← mul_assoc]
  congr 1
  dsimp [h]
  rw [← hs]
  field_simp

/-- Each signed half-cell difference has L² norm one. -/
theorem levy_haar_wavelet_norm (j k : ℕ) : ‖levyHaarWavelet j k‖ = 1 := by
  let a := (k : ℝ)/(2 : ℝ)^j
  let h := 1/(2*(2 : ℝ)^j)
  have hh : 0 < h := by dsimp [h]; positivity
  have hs : (Real.sqrt 2)^j * (Real.sqrt 2)^j = (2 : ℝ)^j := by
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  have he : inner ℝ (levyHaarWavelet j k) (levyHaarWavelet j k) = 1 := by
    change inner ℝ ((Real.sqrt 2)^j • (brownianIntervalVector a (a+h) -
        brownianIntervalVector (a+h) (a+h+h)))
      ((Real.sqrt 2)^j • (brownianIntervalVector a (a+h) -
        brownianIntervalVector (a+h) (a+h+h))) = 1
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      brownianIntervalVector_inner, min_self, max_self, min_eq_left (show a+h ≤ a+h+h by linarith),
      min_eq_right (show a+h ≤ a+h+h by linarith), max_eq_left (show a ≤ a+h by linarith),
      max_eq_right (show a ≤ a+h by linarith), add_sub_cancel_left, sub_self,
      max_eq_left hh.le]
    dsimp [h]
    field_simp
    linear_combination 2 * hs
  rw [real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (levyHaarWavelet j k)]

private theorem tent_unique {j k l : ℕ} {t : ℝ}
    (hk : levyDyadicTent j k t ≠ 0) (hl : levyDyadicTent j l t ≠ 0) : k = l := by
  have bound (r : ℕ) (h : levyDyadicTent j r t ≠ 0) :
      (r : ℝ) < (2 : ℝ)^j * t ∧ (2 : ℝ)^j * t < r + 1 := by
    have hh : 0 < 1 - |2 * ((2 : ℝ)^j * t - r) - 1| := by
      by_contra! hf
      exact h (max_eq_left hf)
    have ha := abs_lt.mp (show |2 * ((2 : ℝ)^j * t - r) - 1| < 1 by linarith)
    constructor <;> linarith [ha.1, ha.2]
  have h₁ := bound k hk
  have h₂ := bound l hl
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have H : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
    linarith
  · have H : (l : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith

private theorem level_bound (x : ℕ → ℝ) (j : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hx : ∀ k ∈ Finset.range (2^j), |x (2^j + k)| ≤ M) (t : ℝ) :
    ‖levyDyadicLevel x j t‖ ≤ (1 / (2 * (Real.sqrt 2)^j)) * M := by
  classical
  have hfactor : 0 ≤ 1 / (2 * (Real.sqrt 2)^j) := by positivity
  rw [levyDyadicLevel, Real.norm_eq_abs, abs_mul, abs_of_nonneg hfactor]
  apply mul_le_mul_of_nonneg_left _ hfactor
  by_cases h : ∃ k ∈ Finset.range (2^j), levyDyadicTent j k t ≠ 0
  · obtain ⟨k, hk, hkt⟩ := h
    rw [Finset.sum_eq_single_of_mem k hk (fun l _ hl => ?_), abs_mul]
    · have ht : |levyDyadicTent j k t| ≤ 1 := by
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le (by norm_num) (sub_le_self _ (abs_nonneg _))
      exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans (by simpa using hx k hk)
    · have hlt : levyDyadicTent j l t = 0 := by
        by_contra hn
        exact hl (tent_unique hn hkt)
      rw [hlt, zero_mul]
  · have hz : ∀ k ∈ Finset.range (2^j), levyDyadicTent j k t * x (2^j+k) = 0 := by
      intro k hk
      rw [not_not.mp ((not_and.mp (not_exists.mp h k)) hk), zero_mul]
    simpa [Finset.sum_eq_zero hz] using hM

private theorem normal_coefficient_max {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX : ∀ k, HasLaw (X k) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, ∀ᶠ j : ℕ in atTop,
      ∀ k ∈ Finset.range (2^j), |X (2^j + k) ω| ≤ (4/3 : ℝ)^j := by
  let r : ℝ := 4/3
  let C := ∫ z : ℝ, |z| ^ (8 : ℕ) ∂(gaussianReal 0 1)
  let bad (j k : ℕ) := {ω | r^j < |X (2^j + k) ω|}
  let block (j : ℕ) := ⋃ k ∈ Finset.range (2^j), bad j k
  have hr : 0 < r := by norm_num [r]
  have hi : Integrable (fun z : ℝ => |z| ^ (8 : ℕ)) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs] using (IsGaussian.memLp_id (gaussianReal 0 1) 8 (by norm_num)).integrable_norm_rpow'
  have htail (j k : ℕ) : P.real (bad j k) ≤ C / (r^j)^8 := by
    let Z := X (2^j+k)
    have hg : Integrable (fun ω => |Z ω| ^ (8 : ℕ)) P := (hX _).integrable_comp hi
    have hm : (∫ ω, |Z ω| ^ (8 : ℕ) ∂P) = C := (hX _).integral_comp hi.aestronglyMeasurable
    have hmark := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P (fun ω => pow_nonneg (abs_nonneg (Z ω)) 8)) hg ((r^j)^8)
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm, ← hm]
    apply le_trans _ hmark
    apply mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)
    intro ω hω
    exact pow_le_pow_left₀ (by positivity : 0 ≤ r^j) (le_of_lt hω) 8
  have hb (j : ℕ) : P (block j) ≤ ENNReal.ofReal (C * (2/r^8)^j) := by
    rw [← ofReal_measureReal (measure_ne_top P (block j))]
    apply ENNReal.ofReal_le_ofReal
    calc
      P.real (block j) ≤ ∑ k ∈ Finset.range (2^j), P.real (bad j k) :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range (2^j), C / (r^j)^8 := Finset.sum_le_sum fun k _ => htail j k
      _ = C * (2/r^8)^j := by
        simp [div_pow, ← pow_mul, Nat.mul_comm j 8]
        ring
  have hs : Summable (fun j : ℕ => C * (2/r^8)^j) :=
    (summable_geometric_of_lt_one (by norm_num [r]) (by norm_num [r])).mul_left C
  have hBC := ae_eventually_notMem ((ENNReal.tsum_le_tsum hb).trans_lt hs.tsum_ofReal_ne_top.lt_top).ne
  filter_upwards [hBC] with ω hω
  filter_upwards [hω] with j hj k hk
  by_contra! hfail
  exact hj (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hfail⟩⟩)

/-- The dyadic tent series with the linear first coefficient converges uniformly
almost surely, and its actual limit is continuous. The proof uses no sample-path
regularity or Gaussian process continuity theorem. -/
theorem levy_dyadic_series_uniform {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hX : ∀ k, HasLaw (X k) (gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P,
      let f := levyDyadicLevel (fun k => X k ω)
      TendstoUniformly (fun N t => t * X 0 ω + ∑ j ∈ Finset.range N, f j t)
        (fun t => t * X 0 ω + ∑' j, f j t) atTop ∧
      Continuous (fun t : ℝ => t * X 0 ω + ∑' j, f j t) := by
  filter_upwards [normal_coefficient_max P X hX] with ω hω
  let f := levyDyadicLevel (fun k => X k ω)
  let ratio := (4/3 : ℝ) / Real.sqrt 2
  have hsqrt : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hratio : 0 ≤ ratio := by dsimp [ratio]; positivity
  have hr : ratio < 1 := by
    apply (div_lt_one (by positivity : 0 < Real.sqrt 2)).mpr
    nlinarith [Real.sqrt_nonneg 2]
  have hs := (summable_geometric_of_lt_one hratio hr).mul_left (1/2 : ℝ)
  have hu : TendstoUniformly (fun N t => ∑ j ∈ Finset.range N, f j t) (fun t => ∑' j, f j t)
      atTop := by
    rw [← tendstoUniformlyOn_univ]
    apply tendstoUniformlyOn_tsum_nat_eventually hs
    filter_upwards [hω] with j hj t _
    apply (level_bound (fun k => X k ω) j ((4/3 : ℝ)^j) (by positivity) hj t).trans_eq
    dsimp [ratio]
    simp only [div_pow]
    ring
  have H : TendstoUniformly (fun N t => t * X 0 ω + ∑ j ∈ Finset.range N, f j t)
      (fun t => t * X 0 ω + ∑' j, f j t) atTop := by
    rw [Metric.tendstoUniformly_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with n hn t
    simpa only [dist_add_left] using hn t
  refine ⟨H, H.continuous (Frequently.of_forall fun n => ?_)⟩
  unfold f levyDyadicLevel levyDyadicTent
  fun_prop

/-- Concrete Lévy series with an actual iid sequence of standard Gaussians, with
the usual first coefficient and lexicographic level indexing starting at 2ʲ. -/
theorem levy_product_series_uniform :
    iIndepFun (fun k (ω : PreBrownianNormalSample) => ω k) preBrownianNormalProduct ∧
    (∀ k, HasLaw (fun ω : PreBrownianNormalSample => ω k) (gaussianReal 0 1)
      preBrownianNormalProduct) ∧
    ∀ᵐ ω ∂preBrownianNormalProduct,
      TendstoUniformly (fun N t => t * ω 0 + ∑ j ∈ Finset.range N, levyDyadicLevel ω j t)
        (fun t => t * ω 0 + ∑' j, levyDyadicLevel ω j t) atTop ∧
      Continuous (fun t : ℝ => t * ω 0 + ∑' j, levyDyadicLevel ω j t) :=
  ⟨preBrownianNormalProduct_independent, preBrownianNormalProduct_law,
    levy_dyadic_series_uniform preBrownianNormalProduct
      (fun k (ω : PreBrownianNormalSample) => ω k) preBrownianNormalProduct_law⟩

end ProSto.Brownian
