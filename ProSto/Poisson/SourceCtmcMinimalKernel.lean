import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Group.LIntegral

/-! Analytic part of the unbounded-rate semigroup for ch-poisson.tex lines 1889–1912:
the minimal kernel `P̄_t = ∑_n P^{(n)}_t` built from the rates `λ > 0` and a jump kernel `K`
by the first-jump recursion, with Chapman–Kolmogorov (no rate bound), `P̄_0 = I`,
sub-stochastic rows and the backward (first-jump) integral equation. The identification
with the actual chain is in `SourceCtmcUnboundedSemigroup`. -/

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology

set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false
noncomputable section
namespace ProSto.Poisson

variable {E : Type*} [Countable E]

/-- `n`-jump part of the minimal transition kernel built from the rates `λ` and the
jump kernel `K`: `P^{(0)}_t(x,y) = 1_{x=y} e^{-λ(x)t}` and
`P^{(n+1)}_t(x,y) = ∫_{(0,t]} λ(x)e^{-λ(x)s} ∑_z K(x,z) P^{(n)}_{t-s}(z,y) ds`. -/
def ctmcMinTerm (lam : E → ℝ) (K : E → E → ℝ≥0∞) : ℕ → ℝ → E → E → ℝ≥0∞
  | 0, t, x, y => if x = y then ENNReal.ofReal (Real.exp (-(lam x * t))) else 0
  | n + 1, t, x, y => ∫⁻ s in Ioc 0 t,
      exponentialPDF (lam x) s * ∑' z, K x z * ctmcMinTerm lam K n (t - s) z y

/-- The minimal kernel `P̄_t(x,y) = ∑_n P^{(n)}_t(x,y)`. -/
def ctmcMinKernel (lam : E → ℝ) (K : E → E → ℝ≥0∞) (t : ℝ) (x y : E) : ℝ≥0∞ :=
  ∑' n, ctmcMinTerm lam K n t x y

variable (lam : E → ℝ) (K : E → E → ℝ≥0∞)

theorem ctmcMinTerm_zero (t : ℝ) (x y : E) :
    ctmcMinTerm lam K 0 t x y = if x = y then ENNReal.ofReal (Real.exp (-(lam x * t))) else 0 :=
  rfl

theorem ctmcMinTerm_succ (n : ℕ) (t : ℝ) (x y : E) :
    ctmcMinTerm lam K (n + 1) t x y = ∫⁻ s in Ioc 0 t,
      exponentialPDF (lam x) s * ∑' z, K x z * ctmcMinTerm lam K n (t - s) z y :=
  rfl

theorem measurable_exponentialPDF' (r : ℝ) : Measurable (exponentialPDF r) :=
  (measurable_exponentialPDFReal r).ennreal_ofReal

theorem ctmcMinTerm_measurable (n : ℕ) (x y : E) :
    Measurable (fun t => ctmcMinTerm lam K n t x y) := by
  induction n generalizing x y with
  | zero =>
    simp only [ctmcMinTerm_zero]
    split_ifs
    · exact (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).ennreal_ofReal
    · exact measurable_const
  | succ n ih =>
    have hS : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ q.2 ≤ q.1} := by
      rw [Set.ofPred_and]
      exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst)
    have hG : Measurable (fun q : ℝ × ℝ => {q : ℝ × ℝ | 0 < q.2 ∧ q.2 ≤ q.1}.indicator
        (fun q => exponentialPDF (lam x) q.2 *
          ∑' z, K x z * ctmcMinTerm lam K n (q.1 - q.2) z y) q) := by
      refine Measurable.indicator ?_ hS
      refine ((measurable_exponentialPDF' _).comp measurable_snd).mul ?_
      exact Measurable.tsum fun z => measurable_const.mul
        ((ih z y).comp (measurable_fst.sub measurable_snd))
    have := hG.lintegral_prod_right' (ν := volume)
    convert this using 1
    funext t
    simp only [ctmcMinTerm_succ]
    rw [← lintegral_indicator measurableSet_Ioc]
    congr 1

theorem ctmcMinTerm_integrand_measurable (n : ℕ) (x y : E) (c : ℝ) :
    Measurable (fun s => exponentialPDF (lam x) s *
      ∑' z, K x z * ctmcMinTerm lam K n (c - s) z y) :=
  (measurable_exponentialPDF' _).mul (Measurable.tsum fun z => measurable_const.mul
    ((ctmcMinTerm_measurable lam K n z y).comp (measurable_const.sub measurable_id)))

theorem ctmcMinKernel_measurable (x y : E) : Measurable (fun t => ctmcMinKernel lam K t x y) :=
  Measurable.tsum fun n => ctmcMinTerm_measurable lam K n x y

/-- The exponential density on `(0,∞)`. -/
theorem exponentialPDF_of_pos' {r s : ℝ} (hs : 0 < s) :
    exponentialPDF r s = ENNReal.ofReal (r * Real.exp (-(r * s))) :=
  exponentialPDF_of_nonneg hs.le

/-- Translating the time of the first jump: `f(v+s) = e^{-λs} f(v)` for `v > 0`, `s ≥ 0`. -/
theorem exponentialPDF_add {r s v : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hv : 0 < v) :
    exponentialPDF r (v + s) = ENNReal.ofReal (Real.exp (-(r * s))) * exponentialPDF r v := by
  rw [exponentialPDF_of_pos' hv, exponentialPDF_of_pos' (by linarith),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [show -(r * (v + s)) = -(r * s) + -(r * v) by ring, Real.exp_add]
  ring

/-- Chapman–Kolmogorov for the `n`-jump parts (convolution identity). -/
theorem ctmcMinTerm_add (hlam : ∀ x, 0 < lam x) (n : ℕ) :
    ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x y : E,
      ctmcMinTerm lam K n (t + s) x y =
        ∑ k ∈ Finset.range (n + 1), ∑' z, ctmcMinTerm lam K k s x z *
          ctmcMinTerm lam K (n - k) t z y := by
  induction n with
  | zero =>
    intro s t hs ht x y
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, ctmcMinTerm_zero]
    rw [tsum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy
        simp only [ite_true]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
      · simp [hxy]
    · intro z hz; simp [Ne.symm hz]
  | succ n ih =>
    intro s t hs ht x y
    rw [ctmcMinTerm_succ, ← Ioc_union_Ioc_eq_Ioc hs (by linarith : s ≤ t + s),
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    -- second part: the first jump happens after time `s`
    have hpart2 : ∫⁻ u in Ioc s (t + s), exponentialPDF (lam x) u *
          ∑' z, K x z * ctmcMinTerm lam K n (t + s - u) z y =
        ∑' w, ctmcMinTerm lam K 0 s x w * ctmcMinTerm lam K (n + 1) t w y := by
      rw [tsum_eq_single x (fun w hw => by simp [ctmcMinTerm_zero, Ne.symm hw])]
      simp only [ctmcMinTerm_zero, ite_true]
      rw [ctmcMinTerm_succ, ← lintegral_const_mul _
        (ctmcMinTerm_integrand_measurable lam K n x y t)]
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      rw [← lintegral_add_right_eq_self _ s]
      congr 1
      funext v
      simp only [indicator, mem_Ioc]
      by_cases hv : 0 < v ∧ v ≤ t
      · have h1 : s < v + s ∧ v + s ≤ t + s := ⟨by linarith [hv.1], by linarith [hv.2]⟩
        rw [if_pos h1, if_pos hv, exponentialPDF_add (hlam x) hs hv.1, mul_assoc,
          show t + s - (v + s) = t - v by ring]
      · have h1 : ¬ (s < v + s ∧ v + s ≤ t + s) := fun h => hv ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [if_neg h1, if_neg hv]
    -- first part: the first jump happens before time `s`
    have hpart1 : ∫⁻ u in Ioc 0 s, exponentialPDF (lam x) u *
          ∑' z, K x z * ctmcMinTerm lam K n (t + s - u) z y =
        ∑ k ∈ Finset.range (n + 1), ∑' w, ctmcMinTerm lam K (k + 1) s x w *
          ctmcMinTerm lam K (n - k) t w y := by
      have hcongr : ∀ u ∈ Ioc 0 s, exponentialPDF (lam x) u *
            ∑' z, K x z * ctmcMinTerm lam K n (t + s - u) z y =
          ∑ k ∈ Finset.range (n + 1), ∑' w, (exponentialPDF (lam x) u *
            ∑' z, K x z * ctmcMinTerm lam K k (s - u) z w) * ctmcMinTerm lam K (n - k) t w y := by
        intro u hu
        have hsu : 0 ≤ s - u := by linarith [hu.2]
        have hrw : ∀ z, ctmcMinTerm lam K n (t + s - u) z y =
            ∑ k ∈ Finset.range (n + 1), ∑' w, ctmcMinTerm lam K k (s - u) z w *
              ctmcMinTerm lam K (n - k) t w y := by
          intro z
          rw [show t + s - u = t + (s - u) by ring]
          exact ih (s - u) t hsu ht z y
        simp_rw [hrw]
        simp_rw [Finset.mul_sum, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, Finset.mul_sum,
          ← ENNReal.tsum_mul_left]
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun w => tsum_congr fun z => ?_
        ring
      rw [setLIntegral_congr_fun measurableSet_Ioc hcongr]
      have hmeas : ∀ k w, Measurable (fun u => (exponentialPDF (lam x) u *
          ∑' z, K x z * ctmcMinTerm lam K k (s - u) z w) * ctmcMinTerm lam K (n - k) t w y) :=
        fun k w => (ctmcMinTerm_integrand_measurable lam K k x w s).mul_const _
      rw [lintegral_finsetSum _ (fun k _ => Measurable.tsum fun w => hmeas k w)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lintegral_tsum (fun w => (hmeas k w).aemeasurable)]
      refine tsum_congr fun w => ?_
      rw [lintegral_mul_const _ (ctmcMinTerm_integrand_measurable lam K k x w s), ctmcMinTerm_succ]
    rw [hpart1, hpart2, Finset.sum_range_succ' _ (n + 1)]
    simp only [Nat.add_sub_add_right, Nat.sub_zero]


/-- Cauchy product in `[0,∞]`. -/
theorem ennreal_tsum_mul_tsum_eq_tsum_sum_range (f g : ℕ → ℝ≥0∞) :
    (∑' n, f n) * (∑' n, g n) = ∑' n, ∑ k ∈ Finset.range (n + 1), f k * g (n - k) := by
  simp_rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun k l ↦ f k * g l]
  have hs : ∀ n, ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2 =
      ∑' b : Finset.antidiagonal n, f b.1.1 * g b.1.2 := fun n => (Finset.tsum_subtype _ _).symm
  simp_rw [hs]
  rw [← ENNReal.tsum_sigma (fun (n : ℕ) (b : ↥(Finset.antidiagonal n)) => f b.1.1 * g b.1.2),
    show (∑' p : (Σ n : ℕ, ↥(Finset.antidiagonal n)), f p.2.1.1 * g p.2.1.2) =
      ∑' x : ℕ × ℕ, f x.1 * g x.2 from
      Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq (fun x : ℕ × ℕ => f x.1 * g x.2),
    ENNReal.tsum_prod (f := fun a b => f a * g b), ← ENNReal.tsum_mul_right]
  exact tsum_congr fun k => ENNReal.tsum_mul_left.symm

/-- Chapman–Kolmogorov for the minimal kernel: `P̄_{t+s} = P̄_s P̄_t`. -/
theorem ctmcMinKernel_add (hlam : ∀ x, 0 < lam x) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : E) :
    ctmcMinKernel lam K (t + s) x y =
      ∑' z, ctmcMinKernel lam K s x z * ctmcMinKernel lam K t z y := by
  unfold ctmcMinKernel
  simp_rw [ctmcMinTerm_add lam K hlam _ s t hs ht x y]
  simp_rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun z => ?_
  rw [ennreal_tsum_mul_tsum_eq_tsum_sum_range]

/-- `P̄_0 = I`. -/
theorem ctmcMinTerm_time_zero (n : ℕ) (x y : E) :
    ctmcMinTerm lam K n 0 x y = if n = 0 ∧ x = y then 1 else 0 := by
  cases n with
  | zero => simp [ctmcMinTerm_zero]
  | succ n => simp [ctmcMinTerm_succ]

theorem ctmcMinKernel_zero (x y : E) : ctmcMinKernel lam K 0 x y = if x = y then 1 else 0 := by
  unfold ctmcMinKernel
  simp_rw [ctmcMinTerm_time_zero]
  rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
  simp

/-- `∫_{(0,t]} λe^{-λs} ds = 1 - e^{-λt}`. -/
theorem lintegral_exponentialPDF_Ioc {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ s in Ioc 0 t, exponentialPDF r s = ENNReal.ofReal (1 - Real.exp (-(r * t))) := by
  have h := lintegral_exponentialPDF_eq_antiDeriv hr t
  rw [if_pos ht, ← Iic_union_Ioc_eq_Iic ht, lintegral_union measurableSet_Ioc
    (Iic_disjoint_Ioc le_rfl), ← setLIntegral_congr Iio_ae_eq_Iic,
    lintegral_exponentialPDF_of_nonpos le_rfl, zero_add] at h
  exact h

/-- Each row of the minimal kernel has mass at most one. -/
theorem ctmcMinKernel_row_le_one (hlam : ∀ x, 0 < lam x) (hK : ∀ x, ∑' y, K x y ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (x : E) : ∑' y, ctmcMinKernel lam K t x y ≤ 1 := by
  have key : ∀ N : ℕ, ∀ t, 0 ≤ t → ∀ x,
      ∑' y, ∑ n ∈ Finset.range N, ctmcMinTerm lam K n t x y ≤ 1 := by
    intro N
    induction N with
    | zero => intro t _ x; simp
    | succ N ih =>
      intro t ht x
      simp_rw [Finset.sum_range_succ']
      rw [ENNReal.tsum_add]
      have h0 : ∑' y, ctmcMinTerm lam K 0 t x y = ENNReal.ofReal (Real.exp (-(lam x * t))) := by
        simp_rw [ctmcMinTerm_zero]
        rw [tsum_eq_single x (fun y hy => by simp [Ne.symm hy])]
        simp
      have h1 : ∑' y, ∑ n ∈ Finset.range N, ctmcMinTerm lam K (n + 1) t x y ≤
          ENNReal.ofReal (1 - Real.exp (-(lam x * t))) := by
        simp_rw [ctmcMinTerm_succ]
        rw [← lintegral_exponentialPDF_Ioc (hlam x) ht]
        have hm : ∀ n y, Measurable (fun s => exponentialPDF (lam x) s *
            ∑' z, K x z * ctmcMinTerm lam K n (t - s) z y) :=
          fun n y => ctmcMinTerm_integrand_measurable lam K n x y t
        simp_rw [← lintegral_finsetSum _ (fun n _ => hm n _)]
        rw [← lintegral_tsum (fun y => (Finset.measurable_sum _ (fun n _ => hm n y)).aemeasurable)]
        refine setLIntegral_mono (measurable_exponentialPDF' _) fun u hu => ?_
        simp_rw [← Finset.mul_sum]
        rw [ENNReal.tsum_mul_left]
        calc exponentialPDF (lam x) u * ∑' y, ∑ n ∈ Finset.range N,
              ∑' z, K x z * ctmcMinTerm lam K n (t - u) z y
            = exponentialPDF (lam x) u * ∑' z, K x z *
                ∑' y, ∑ n ∈ Finset.range N, ctmcMinTerm lam K n (t - u) z y := by
              congr 1
              simp_rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
              rw [ENNReal.tsum_comm]
              refine tsum_congr fun z => ?_
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun y => ?_
              rw [Finset.mul_sum]
          _ ≤ exponentialPDF (lam x) u * ∑' z, K x z * 1 := by
              gcongr with z
              exact ih (t - u) (by linarith [hu.2]) z
          _ ≤ exponentialPDF (lam x) u * 1 := by
              gcongr
              simpa using hK x
          _ = exponentialPDF (lam x) u := mul_one _
      rw [h0, add_comm]
      calc ENNReal.ofReal (Real.exp (-(lam x * t))) +
            ∑' y, ∑ n ∈ Finset.range N, ctmcMinTerm lam K (n + 1) t x y
          ≤ ENNReal.ofReal (Real.exp (-(lam x * t))) +
              ENNReal.ofReal (1 - Real.exp (-(lam x * t))) := by gcongr
        _ = 1 := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le]
          · simp
          · have : Real.exp (-(lam x * t)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by nlinarith [hlam x])
            linarith
  unfold ctmcMinKernel
  rw [ENNReal.tsum_comm, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  exact key N t ht x

theorem ctmcMinKernel_le_one (hlam : ∀ x, 0 < lam x) (hK : ∀ x, ∑' y, K x y ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (x y : E) : ctmcMinKernel lam K t x y ≤ 1 :=
  (ENNReal.le_tsum y).trans (ctmcMinKernel_row_le_one lam K hlam hK ht x)

/-- Backward (first-jump) integral equation for the minimal kernel. -/
theorem ctmcMinKernel_backward_integral (t : ℝ) (x y : E) :
    ctmcMinKernel lam K t x y = ctmcMinTerm lam K 0 t x y + ∫⁻ s in Ioc 0 t,
      exponentialPDF (lam x) s * ∑' z, K x z * ctmcMinKernel lam K (t - s) z y := by
  unfold ctmcMinKernel
  rw [tsum_eq_zero_add' ENNReal.summable]
  congr 1
  simp_rw [ctmcMinTerm_succ]
  rw [← lintegral_tsum (fun n => (ctmcMinTerm_integrand_measurable lam K n x y t).aemeasurable)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun z => ENNReal.tsum_mul_left

end ProSto.Poisson
