import ProSto.Markov.SourceGaltonWatsonExtinction
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Convex.Slope

/-! Yaglom's theorem for the sub-critical Galton–Watson process, `ch-markov.tex`
lines 4626–4632 ("Distribution quasi-stationnaire").

Under the chapter's standing assumptions (`Z_0 = 1`, `p_0 + p_1 < 1`, finite mean `m`)
and `m < 1`: `P(T < ∞) = 1`, `Z_n → 0` a.s., and `Loi(Z_n | Z_n > 0)` converges
(weakly, and atom by atom) to a probability `ν` on `ℕ* ` whose generating function `h`
satisfies `(h - 1) ∘ g = m (h - 1)`. No moment condition beyond `m < ∞` is needed (the
`E(Z_1 log Z_1) < ∞` condition only governs the finiteness of the mean of `ν`).

Proof (generating functions): with `g_n = g^{∘n}` and `D_n(s) = (1-g_n(s))/(1-g_n(0))`,
`1 - D_n` is the generating function of `Loi(Z_n | Z_n > 0)`; convexity of `g` makes the
secant slope `Γ(x) = (1-g(x))/(1-x)` nondecreasing, so `D_n(s) ↑ D(s)`; the identity
`D_n(g(s)) = D_{n+1}(s) Γ(g_n(0))` and `Γ(g_n(0)) → g'(1^-) = m` give `D ∘ g = m D`, hence
`D(g_n(0)) = m^n → 0`, which is the properness of the limit. A continuity theorem for
generating functions of laws on `ℕ` (proved below, by an elementary tail estimate)
turns pointwise convergence on `[0,1)` into convergence of every atom, and Scheffé's
argument gives weak convergence. -/

open MeasureTheory ProbabilityTheory Filter Topology Set ProSto.Conditioning
open scoped ENNReal

noncomputable section
namespace ProSto.Markov

/-! ### Continuity theorem for generating functions of (sub-)probabilities on `ℕ` -/

lemma pgf_tail_estimate (a : ℕ → ℝ) (h0 : ∀ j, 0 ≤ a j) (hs : Summable a)
    (h1 : ∑' j, a j ≤ 1) (k : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑' j, a j * s ^ j = ∑ j ∈ Finset.range k, a j * s ^ j +
        s ^ k * (a k + ∑' j, a (j + 1 + k) * s ^ (j + 1)) ∧
      0 ≤ ∑' j, a (j + 1 + k) * s ^ (j + 1) ∧ ∑' j, a (j + 1 + k) * s ^ (j + 1) ≤ s := by
  have hsum : Summable fun j => a j * s ^ j :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (h0 j) (pow_nonneg hs0 j))
      (fun j => mul_le_of_le_one_right (h0 j) (pow_le_one₀ hs0 hs1)) hs
  have hk : Summable fun j => a (j + k) * s ^ (j + k) := (summable_nat_add_iff k).2 hsum
  have ha1 : Summable fun j => a (j + 1 + k) := by
    have := (summable_nat_add_iff (1 + k)).2 hs
    simpa only [add_assoc] using this
  have ht : Summable fun j => a (j + 1 + k) * s ^ (j + 1) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (h0 _) (pow_nonneg hs0 _))
      (fun j => mul_le_of_le_one_right (h0 _) (pow_le_one₀ hs0 hs1)) ha1
  refine ⟨?_, tsum_nonneg fun j => mul_nonneg (h0 _) (pow_nonneg hs0 _), ?_⟩
  · rw [← hsum.sum_add_tsum_nat_add k, hk.tsum_eq_zero_add]
    congr 1
    rw [mul_add, ← tsum_mul_left]
    simp only [zero_add]
    congr 1
    · ring
    · congr 1; funext j; rw [show j + 1 + k = (j + 1) + k from rfl, pow_add]; ring
  · calc ∑' j, a (j + 1 + k) * s ^ (j + 1) ≤ ∑' j, a (j + 1 + k) * s :=
          Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left
            (by rw [pow_succ]; exact mul_le_of_le_one_left hs0 (pow_le_one₀ hs0 hs1)) (h0 _))
            ht (ha1.mul_right s)
      _ = (∑' j, a (j + 1 + k)) * s := tsum_mul_right
      _ ≤ 1 * s := by
          refine mul_le_mul_of_nonneg_right ?_ hs0
          refine le_trans ?_ h1
          exact Summable.tsum_le_tsum_of_inj (fun j => j + 1 + k)
            (fun i j h => by simpa using h) (fun c _ => h0 c) (fun i => le_rfl) ha1 hs
      _ = s := one_mul s

/-- Continuity theorem, atom by atom: if the generating functions of sub-probability
vectors `a n` converge pointwise on `[0,1)`, every coefficient `a n k` converges. -/
lemma pgf_coeff_converge (a : ℕ → ℕ → ℝ) (h0 : ∀ n j, 0 ≤ a n j) (hs : ∀ n, Summable (a n))
    (h1 : ∀ n, ∑' j, a n j ≤ 1) (L : ℝ → ℝ)
    (hL : ∀ s ∈ Ico (0 : ℝ) 1, Tendsto (fun n => ∑' j, a n j * s ^ j) atTop (𝓝 (L s)))
    (k : ℕ) : ∃ c, Tendsto (fun n => a n k) atTop (𝓝 c) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  let cc : ℕ → ℝ := fun j => if h : j < k then Classical.choose (ih j h) else 0
  have hcc : ∀ j ∈ Finset.range k, Tendsto (fun n => a n j) atTop (𝓝 (cc j)) := by
    intro j hj
    have hj' : j < k := Finset.mem_range.mp hj
    simp only [cc, hj', ↓reduceDIte]
    exact Classical.choose_spec (ih j hj')
  let R : ℕ → ℝ → ℝ := fun n s =>
    (∑' j, a n j * s ^ j - ∑ j ∈ Finset.range k, a n j * s ^ j) / s ^ k
  have hRt : ∀ s ∈ Ico (0 : ℝ) 1, Tendsto (fun n => R n s) atTop
      (𝓝 ((L s - ∑ j ∈ Finset.range k, cc j * s ^ j) / s ^ k)) := by
    intro s hs
    refine ((hL s hs).sub (tendsto_finsetSum _ fun j hj => (hcc j hj).mul_const _)).div_const _
  have hest : ∀ n, ∀ s ∈ Ioo (0 : ℝ) 1, |R n s - a n k| ≤ s := by
    intro n s hs'
    obtain ⟨he, hT0, hT1⟩ := pgf_tail_estimate (a n) (h0 n) (hs n) (h1 n) k hs'.1.le hs'.2.le
    have hsk : s ^ k ≠ 0 := pow_ne_zero _ hs'.1.ne'
    have : R n s - a n k = ∑' j, a n (j + 1 + k) * s ^ (j + 1) := by
      simp only [R]
      rw [he, add_sub_cancel_left, mul_div_cancel_left₀ _ hsk]
      ring
    rw [this, abs_of_nonneg hT0]
    exact hT1
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  set s := min (ε / 3) (1 / 2) with hsdef
  have hs0 : 0 < s := lt_min (by positivity) (by norm_num)
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsε : s ≤ ε / 3 := min_le_left _ _
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (hRt s ⟨hs0.le, hs1⟩).cauchySeq (ε / 3)
    (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have e1 := hest n s ⟨hs0, hs1⟩
  have e2 := hest N s ⟨hs0, hs1⟩
  have e3 := hN n hn
  rw [Real.dist_eq] at e3 ⊢
  rw [abs_le] at e1 e2
  rw [abs_lt] at e3 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- Continuity theorem for generating functions on `ℕ`: the atoms converge, and the
limit vector is a sub-probability whose generating function is the limit. -/
lemma pgf_limit_vector (a : ℕ → ℕ → ℝ) (h0 : ∀ n j, 0 ≤ a n j) (hs : ∀ n, Summable (a n))
    (h1 : ∀ n, ∑' j, a n j ≤ 1) (L : ℝ → ℝ)
    (hL : ∀ s ∈ Ico (0 : ℝ) 1, Tendsto (fun n => ∑' j, a n j * s ^ j) atTop (𝓝 (L s))) :
    ∃ c : ℕ → ℝ, (∀ j, Tendsto (fun n => a n j) atTop (𝓝 (c j))) ∧ (∀ j, 0 ≤ c j) ∧
      Summable c ∧ ∑' j, c j ≤ 1 ∧ ∀ s ∈ Ico (0 : ℝ) 1, ∑' j, c j * s ^ j = L s := by
  choose c hc using pgf_coeff_converge a h0 hs h1 L hL
  have hle1 : ∀ n j, a n j ≤ 1 := fun n j =>
    le_trans ((hs n).le_tsum j (fun i _ => h0 n i)) (h1 n)
  have hc0 : ∀ j, 0 ≤ c j := fun j => ge_of_tendsto' (hc j) fun n => h0 n j
  have hpart : ∀ K, ∑ j ∈ Finset.range K, c j ≤ 1 := by
    intro K
    have hT : Tendsto (fun n => ∑ j ∈ Finset.range K, a n j) atTop
        (𝓝 (∑ j ∈ Finset.range K, c j)) := tendsto_finsetSum _ fun j _ => hc j
    refine le_of_tendsto' hT fun n => le_trans ?_ (h1 n)
    exact (hs n).sum_le_tsum _ (fun i _ => h0 n i)
  have hcs : Summable c := summable_of_sum_range_le hc0 hpart
  refine ⟨c, hc, hc0, hcs, Real.tsum_le_of_sum_range_le hc0 hpart, fun s hs' => ?_⟩
  refine tendsto_nhds_unique (tendsto_tsum_of_dominated_convergence (bound := fun j => s ^ j)
    (summable_geometric_of_lt_one hs'.1 hs'.2) (fun j => (hc j).mul_const _) ?_) (hL s hs')
  refine Eventually.of_forall fun n j => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 n j) (pow_nonneg hs'.1 j))]
  exact mul_le_of_le_one_left (pow_nonneg hs'.1 j) (hle1 n j)

/-- Scheffé: atomwise convergence of probability vectors on `ℕ` gives convergence of
the expectations of every bounded function. -/
lemma prob_vector_bounded_tendsto (a : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (h0 : ∀ n j, 0 ≤ a n j)
    (hs : ∀ n, Summable (a n)) (h1 : ∀ n, ∑' j, a n j = 1) (hc0 : ∀ j, 0 ≤ c j)
    (hcs : Summable c) (hc1 : ∑' j, c j = 1) (hconv : ∀ j, Tendsto (fun n => a n j) atTop (𝓝 (c j)))
    (f : ℕ → ℝ) (C : ℝ) (hf : ∀ j, |f j| ≤ C) :
    Tendsto (fun n => ∑' j, a n j * f j) atTop (𝓝 (∑' j, c j * f j)) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hf 0)
  -- `∑ |a n j - c j| → 0`
  have hpos : Tendsto (fun n => ∑' j, max (c j - a n j) 0) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (bound := c) (g := fun _ => (0 : ℝ))
      (f := fun n j => max (c j - a n j) 0) hcs
      (fun j => by
        have := ((tendsto_const_nhds (x := c j)).sub (hconv j)).max
          (tendsto_const_nhds (x := (0 : ℝ)))
        simpa using this)
      (Eventually.of_forall fun n j => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [h0 n j]) (hc0 j))
    simpa using this
  have habs : ∀ n, ∑' j, |a n j - c j| = 2 * ∑' j, max (c j - a n j) 0 := by
    intro n
    have hs1 : Summable fun j => a n j - c j := (hs n).sub hcs
    have hs2 : Summable fun j => max (c j - a n j) 0 :=
      Summable.of_nonneg_of_le (fun j => le_max_right _ _)
        (fun j => max_le (by linarith [h0 n j]) (hc0 j)) hcs
    have e : (fun j => |a n j - c j|) = fun j => (a n j - c j) + 2 * max (c j - a n j) 0 := by
      funext j
      rcases le_total (c j) (a n j) with h | h
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    rw [e, hs1.tsum_add (hs2.mul_left 2), (hs n).tsum_sub hcs, h1 n, hc1, tsum_mul_left]
    ring
  have hzero : Tendsto (fun n => C * ∑' j, |a n j - c j|) atTop (𝓝 0) := by
    simp only [habs]
    simpa using (hpos.const_mul 2).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hzero
  have hsa : Summable fun j => a n j * f j :=
    Summable.of_norm_bounded ((hs n).mul_right C) (fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 n j)]
      exact mul_le_mul_of_nonneg_left (hf j) (h0 n j))
  have hsc : Summable fun j => c j * f j :=
    Summable.of_norm_bounded (hcs.mul_right C) (fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 j)]
      exact mul_le_mul_of_nonneg_left (hf j) (hc0 j))
  have hsd : Summable fun j => |a n j - c j| := ((hs n).sub hcs).abs
  rw [← hsa.tsum_sub hsc]
  calc ‖∑' j, (a n j * f j - c j * f j)‖ ≤ ∑' j, ‖a n j * f j - c j * f j‖ :=
        norm_tsum_le_tsum_norm ((hsa.sub hsc).norm)
    _ ≤ ∑' j, C * |a n j - c j| := by
        refine Summable.tsum_le_tsum (fun j => ?_) (hsa.sub hsc).norm (hsd.mul_left C)
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hf j) (abs_nonneg _)
    _ = C * ∑' j, |a n j - c j| := tsum_mul_left

/-! ### Generating-function analysis of `Loi(Z_n | Z_n > 0)` -/

section PGF

variable {μ : Measure ℕ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma gw_p0_lt_one (hp01 : μ.real {0} + μ.real {1} < 1) : μ.real {0} < 1 := by
  have := measureReal_nonneg (μ := μ) (s := {1}); linarith

lemma gwPGF_lt_one (hp01 : μ.real {0} + μ.real {1} < 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    gwPGF μ s < 1 := by
  have h := (gwPGF_convexOn (μ := μ)).2 (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩) (show (0 : ℝ) ≤ 1 - s by linarith)
    hs0 (by ring : 1 - s + s = 1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, gwPGF_zero, gwPGF_one] at h
  have := gw_p0_lt_one hp01
  nlinarith

lemma gw_iter_lt_one (hp01 : μ.real {0} + μ.real {1} < 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (n : ℕ) : (gwPGF μ)^[n] s < 1 := by
  induction n with
  | zero => exact hs1
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact gwPGF_lt_one hp01 (gwPGF_iterate_mem μ ⟨hs0, hs1.le⟩ n).1 ih

lemma gw_iter_mono {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t)
    (n : ℕ) : (gwPGF μ)^[n] s ≤ (gwPGF μ)^[n] t := by
  induction n with
  | zero => exact hst
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact gwPGF_monotoneOn μ (gwPGF_iterate_mem μ hs n) (gwPGF_iterate_mem μ ht n) ih

/-- Secant slope `Γ(x) = (1 - g(x))/(1 - x)` of `g` at `1`. -/
def gwSecant (μ : Measure ℕ) (x : ℝ) : ℝ := (1 - gwPGF μ x) / (1 - x)

lemma gwSecant_eq_slope (x : ℝ) : gwSecant μ x = slope (gwPGF μ) 1 x := by
  rw [slope_def_field, gwPGF_one, gwSecant,
    show 1 - gwPGF μ x = -(gwPGF μ x - 1) by ring, show (1 : ℝ) - x = -(x - 1) by ring,
    neg_div_neg_eq]

lemma gwSecant_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    gwSecant μ x ≤ gwSecant μ y := by
  have h := (gwPGF_convexOn (μ := μ)).secant_mono (a := 1) ⟨zero_le_one, le_rfl⟩
    ⟨hx, by linarith⟩ ⟨by linarith, hy.le⟩ (by linarith : x ≠ 1).symm.symm (by linarith : y ≠ 1) hxy
  rw [gwSecant_eq_slope, gwSecant_eq_slope, slope_def_field, slope_def_field]
  exact h

lemma gwSecant_pos (hp01 : μ.real {0} + μ.real {1} < 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 < gwSecant μ x :=
  div_pos (sub_pos.2 (gwPGF_lt_one hp01 hx0 hx1)) (sub_pos.2 hx1)

omit [IsProbabilityMeasure μ] in
lemma gw_one_sub_succ (x : ℝ) (hx1 : x < 1) :
    1 - gwPGF μ x = gwSecant μ x * (1 - x) := by
  rw [gwSecant, div_mul_cancel₀ _ (sub_ne_zero.2 hx1.ne')]

/-- Sub-critical case: the iterates `g_n(0) = P(Z_n = 0)` increase to `1`. -/
lemma gw_iter_zero_tendsto_one (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ)
    (hp01 : μ.real {0} + μ.real {1} < 1) (hm : galtonWatsonOffspringMean μ ≤ 1) :
    Tendsto (fun n => (gwPGF μ)^[n] 0) atTop (𝓝 1) := by
  obtain ⟨ρ, hρ, hT, hfix, -⟩ := gwPGF_iterate_zero_tendsto_smallest_fixed (μ := μ)
  rwa [gwPGF_fixed_eq_one_of_mean_le_one hμ hp01 hm hρ hfix] at hT

lemma gwSecant_iter_tendsto (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ)
    (hp01 : μ.real {0} + μ.real {1} < 1) (hm : galtonWatsonOffspringMean μ ≤ 1) :
    Tendsto (fun n => gwSecant μ ((gwPGF μ)^[n] 0)) atTop (𝓝 (galtonWatsonOffspringMean μ)) := by
  have h := hasDerivWithinAt_iff_tendsto_slope.1 (gwPGF_hasDerivWithinAt_one hμ)
  rw [Iic_sdiff_right] at h
  have h' : Tendsto (gwSecant μ) (𝓝[Iio 1] 1) (𝓝 (galtonWatsonOffspringMean μ)) := by
    have e : gwSecant μ = slope (gwPGF μ) 1 := funext gwSecant_eq_slope
    rw [e]; exact h
  exact h'.comp (tendsto_nhdsWithin_iff.2 ⟨gw_iter_zero_tendsto_one hμ hp01 hm,
    Eventually.of_forall fun n => gw_iter_lt_one hp01 le_rfl zero_lt_one n⟩)

/-- `D_n(s) = (1 - g_n(s)) / (1 - g_n(0))`, so that `1 - D_n` is the generating function of
`Loi(Z_n | Z_n > 0)`. -/
def gwYaglomDefect (μ : Measure ℕ) (n : ℕ) (s : ℝ) : ℝ :=
  (1 - (gwPGF μ)^[n] s) / (1 - (gwPGF μ)^[n] 0)

variable (hp01 : μ.real {0} + μ.real {1} < 1)
include hp01

lemma gwYaglomDefect_zero (n : ℕ) : gwYaglomDefect μ n 0 = 1 :=
  div_self (sub_ne_zero.2 (gw_iter_lt_one hp01 le_rfl zero_lt_one n).ne')

lemma gwYaglomDefect_nonneg (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ gwYaglomDefect μ n s :=
  div_nonneg (sub_nonneg.2 (gwPGF_iterate_mem μ hs n).2)
    (sub_pos.2 (gw_iter_lt_one hp01 le_rfl zero_lt_one n)).le

lemma gwYaglomDefect_le_one (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    gwYaglomDefect μ n s ≤ 1 := by
  rw [gwYaglomDefect, div_le_one (sub_pos.2 (gw_iter_lt_one hp01 le_rfl zero_lt_one n))]
  linarith [gw_iter_mono (μ := μ) ⟨le_rfl, zero_le_one⟩ hs hs.1 n]

lemma gwYaglomDefect_succ (n : ℕ) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    gwYaglomDefect μ (n + 1) s * gwSecant μ ((gwPGF μ)^[n] 0) =
      gwYaglomDefect μ n s * gwSecant μ ((gwPGF μ)^[n] s) := by
  have h0 := gw_iter_lt_one hp01 (μ := μ) le_rfl zero_lt_one n
  have hs1 := gw_iter_lt_one hp01 (μ := μ) hs.1 hs.2 n
  have hΓ0 := gwSecant_pos hp01 (gwPGF_iterate_mem μ ⟨le_rfl, zero_le_one⟩ n).1 h0
  unfold gwYaglomDefect
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', gw_one_sub_succ _ hs1,
    gw_one_sub_succ _ h0]
  have : (1 : ℝ) - (gwPGF μ)^[n] 0 ≠ 0 := sub_ne_zero.2 h0.ne'
  field_simp

lemma gwYaglomDefect_mono (n : ℕ) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    gwYaglomDefect μ n s ≤ gwYaglomDefect μ (n + 1) s := by
  have h0 := gw_iter_lt_one hp01 (μ := μ) le_rfl zero_lt_one n
  have hΓ0 := gwSecant_pos hp01 (gwPGF_iterate_mem μ ⟨le_rfl, zero_le_one⟩ n).1 h0
  have hmono : gwSecant μ ((gwPGF μ)^[n] 0) ≤ gwSecant μ ((gwPGF μ)^[n] s) :=
    gwSecant_mono (gwPGF_iterate_mem μ ⟨le_rfl, zero_le_one⟩ n).1
      (gw_iter_mono ⟨le_rfl, zero_le_one⟩ ⟨hs.1, hs.2.le⟩ hs.1 n)
      (gw_iter_lt_one hp01 hs.1 hs.2 n)
  have e := gwYaglomDefect_succ hp01 n hs
  have hD := gwYaglomDefect_nonneg hp01 (μ := μ) n ⟨hs.1, hs.2.le⟩
  by_contra hlt'
  have hlt := not_le.mp hlt'
  have : gwYaglomDefect μ (n + 1) s * gwSecant μ ((gwPGF μ)^[n] 0) <
      gwYaglomDefect μ n s * gwSecant μ ((gwPGF μ)^[n] 0) :=
    mul_lt_mul_of_pos_right hlt hΓ0
  nlinarith [mul_le_mul_of_nonneg_left hmono hD]

lemma gwYaglomDefect_shift (n : ℕ) (s : ℝ) :
    gwYaglomDefect μ n (gwPGF μ s) =
      gwYaglomDefect μ (n + 1) s * gwSecant μ ((gwPGF μ)^[n] 0) := by
  have h0 := gw_iter_lt_one hp01 (μ := μ) le_rfl zero_lt_one n
  have h0' := gw_iter_lt_one hp01 (μ := μ) le_rfl zero_lt_one (n + 1)
  unfold gwYaglomDefect
  rw [← Function.iterate_succ_apply (gwPGF μ) n s]
  have e : 1 - (gwPGF μ)^[n + 1] 0 = gwSecant μ ((gwPGF μ)^[n] 0) * (1 - (gwPGF μ)^[n] 0) := by
    rw [Function.iterate_succ_apply', gw_one_sub_succ _ h0]
  rw [e]
  have : (1 : ℝ) - (gwPGF μ)^[n] 0 ≠ 0 := sub_ne_zero.2 h0.ne'
  have hΓ0 := gwSecant_pos hp01 (gwPGF_iterate_mem μ ⟨le_rfl, zero_le_one⟩ n).1 h0
  field_simp

/-- The limit `D(s) = lim ↑ D_n(s)`. -/
def gwYaglomLimitDefect (μ : Measure ℕ) (s : ℝ) : ℝ := ⨆ n, gwYaglomDefect μ n s

lemma gwYaglomDefect_tendsto {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun n => gwYaglomDefect μ n s) atTop (𝓝 (gwYaglomLimitDefect μ s)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => gwYaglomDefect_mono hp01 n hs)
    ⟨1, by rintro _ ⟨n, rfl⟩; exact gwYaglomDefect_le_one hp01 n ⟨hs.1, hs.2.le⟩⟩

lemma gwYaglomLimitDefect_mem {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    gwYaglomLimitDefect μ s ∈ Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (gwYaglomDefect_tendsto hp01 hs)
    (Eventually.of_forall fun n => ⟨gwYaglomDefect_nonneg hp01 n ⟨hs.1, hs.2.le⟩,
      gwYaglomDefect_le_one hp01 n ⟨hs.1, hs.2.le⟩⟩)

lemma gwYaglomLimitDefect_zero : gwYaglomLimitDefect μ 0 = 1 :=
  tendsto_nhds_unique (gwYaglomDefect_tendsto hp01 ⟨le_rfl, zero_lt_one⟩)
    (by simp only [gwYaglomDefect_zero hp01]; exact tendsto_const_nhds)

/-- Functional equation `D ∘ g = m D` on `[0,1)`. -/
lemma gwYaglomLimitDefect_functional (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ)
    (hm : galtonWatsonOffspringMean μ ≤ 1) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    gwYaglomLimitDefect μ (gwPGF μ s) = galtonWatsonOffspringMean μ * gwYaglomLimitDefect μ s := by
  have hgs : gwPGF μ s ∈ Ico (0 : ℝ) 1 :=
    ⟨(gwPGF_mem μ ⟨hs.1, hs.2.le⟩).1, gwPGF_lt_one hp01 hs.1 hs.2⟩
  have h1 := gwYaglomDefect_tendsto hp01 hgs
  have h2 : Tendsto (fun n => gwYaglomDefect μ (n + 1) s * gwSecant μ ((gwPGF μ)^[n] 0)) atTop
      (𝓝 (gwYaglomLimitDefect μ s * galtonWatsonOffspringMean μ)) :=
    ((tendsto_add_atTop_iff_nat 1).2 (gwYaglomDefect_tendsto hp01 hs)).mul
      (gwSecant_iter_tendsto hμ hp01 hm)
  rw [mul_comm]
  exact tendsto_nhds_unique h1 (h2.congr fun n => (gwYaglomDefect_shift hp01 n s).symm)

lemma gwYaglomLimitDefect_iter (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ)
    (hm : galtonWatsonOffspringMean μ ≤ 1) (n : ℕ) :
    gwYaglomLimitDefect μ ((gwPGF μ)^[n] 0) = galtonWatsonOffspringMean μ ^ n := by
  induction n with
  | zero => simpa using gwYaglomLimitDefect_zero hp01
  | succ n ih =>
    rw [Function.iterate_succ_apply', gwYaglomLimitDefect_functional hp01 hμ hm
      ⟨(gwPGF_iterate_mem μ ⟨le_rfl, zero_le_one⟩ n).1, gw_iter_lt_one hp01 le_rfl zero_lt_one n⟩,
      ih, pow_succ, mul_comm]

end PGF

/-! ### The actual conditional laws `Loi(Z_n | Z_n > 0)` -/

lemma tsum_measure_singleton_nat (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ∑' j, ν {j} = 1 := by
  rw [← measure_iUnion (fun i j hij => disjoint_singleton.2 hij)
    (fun _ => measurableSet_singleton _), iUnion_of_singleton, measure_univ]

lemma summable_measureReal_singleton_nat (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    Summable (fun j => ν.real {j}) ∧ ∑' j, ν.real {j} = 1 := by
  have h := tsum_measure_singleton_nat ν
  refine ⟨ENNReal.summable_toReal (by rw [h]; exact ENNReal.one_ne_top), ?_⟩
  simp only [measureReal_def]
  rw [← ENNReal.tsum_toReal_eq (fun j => measure_ne_top ν {j}), h, ENNReal.toReal_one]

section Model

local notation "Row" => ℕ → ℕ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℕ} [IsProbabilityMeasure μ] {V : ℕ → Ω → Row}

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma gw_survival_set_eq (n : ℕ) :
    {ω | 0 < gwGeneration V n ω} = {ω | gwGeneration V n ω = 0}ᶜ := by
  ext ω; simp [Nat.pos_iff_ne_zero]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma gw_survival_measurable (hM : IsGaltonWatsonModel P μ V) (n : ℕ) :
    MeasurableSet {ω | 0 < gwGeneration V n ω} := by
  rw [gw_survival_set_eq]
  exact ((gwGeneration_measurable hM.measurable n) (measurableSet_singleton 0)).compl

/-- `P(Z_n > 0) = 1 - g_n(0)`. -/
lemma gw_survival_prob (hM : IsGaltonWatsonModel P μ V) (n : ℕ) :
    P.real {ω | 0 < gwGeneration V n ω} = 1 - (gwPGF μ)^[n] 0 := by
  rw [gw_survival_set_eq, probReal_compl_eq_one_sub (s := {ω | gwGeneration V n ω = 0})
    ((gwGeneration_measurable hM.measurable n) (measurableSet_singleton 0)),
    hM.prob_generation_zero n]

/-- Generating function of `Loi(Z_n | Z_n > 0)`: `E(s^{Z_n} | Z_n > 0) = 1 - D_n(s)`. -/
lemma gw_cond_pgf (hM : IsGaltonWatsonModel P μ V) (hp01 : μ.real {0} + μ.real {1} < 1)
    (n : ℕ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ ω, s ^ (gwGeneration V n ω) ∂(P[|{ω | 0 < gwGeneration V n ω}]) =
      1 - gwYaglomDefect μ n s := by
  set A := {ω | 0 < gwGeneration V n ω}
  have hA : MeasurableSet A := gw_survival_measurable hM n
  have hZ := gwGeneration_measurable hM.measurable n
  have hint : Integrable (fun ω => s ^ (gwGeneration V n ω)) P :=
    (integrable_const (1 : ℝ)).mono' ((measurable_of_countable (fun y : ℕ => s ^ y)).comp
      hZ).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1 _)]
        exact pow_le_one₀ hs.1 hs.2)
  have hsplit := integral_add_compl hA hint
  have hAc : Aᶜ = {ω | gwGeneration V n ω = 0} := by
    simp only [A]; rw [gw_survival_set_eq, compl_compl]
  have hc : ∫ ω in Aᶜ, s ^ (gwGeneration V n ω) ∂P = (gwPGF μ)^[n] 0 := by
    rw [setIntegral_congr_fun hA.compl (g := fun _ => (1 : ℝ)) (fun ω hω => by
      simp only [A, mem_compl_iff, mem_ofPred_eq, not_lt, Nat.le_zero] at hω
      simp [hω]), setIntegral_const, smul_eq_mul, mul_one, hAc,
      hM.prob_generation_zero n]
  rw [hc, hM.pgf_generation n s hs] at hsplit
  have hPA := gw_survival_prob hM n
  have h0 := gw_iter_lt_one hp01 (μ := μ) le_rfl zero_lt_one n
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, hPA,
    smul_eq_mul, gwYaglomDefect]
  have : (1 : ℝ) - (gwPGF μ)^[n] 0 ≠ 0 := sub_ne_zero.2 h0.ne'
  rw [show ∫ ω in A, s ^ (gwGeneration V n ω) ∂P = (gwPGF μ)^[n] s - (gwPGF μ)^[n] 0 by linarith]
  field_simp
  ring

/-- **Yaglom's theorem** (`ch-markov.tex` lines 4626–4632), sub-critical case `m < 1`, for
every source Galton–Watson model (`Z_0 = 1`, `p_0 + p_1 < 1`, finite mean `m`):
`P(T < ∞) = 1` and `Z_n → 0` almost surely; `P(Z_n > 0) > 0` for all `n`; and there is a
probability `ν` on `ℕ` with `ν{0} = 0` (a law on `ℕ*`) such that `Loi(Z_n | Z_n > 0) → ν`
atom by atom and weakly (`E(f(Z_n) | Z_n > 0) → ∫ f dν` for every bounded `f`), whose
generating function `h = gwPGF ν` satisfies `(h - 1) ∘ g = m (h - 1)` on `[0,1]`. -/
theorem source_galtonWatson_yaglom (hM : IsGaltonWatsonModel P μ V)
    (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) (hp01 : μ.real {0} + μ.real {1} < 1)
    (hm : galtonWatsonOffspringMean μ < 1) :
    P.real {ω | gwExtinctionTime V ω < ⊤} = 1 ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => gwGeneration V n ω) atTop (𝓝 0)) ∧
    (∀ n, 0 < P.real {ω | 0 < gwGeneration V n ω}) ∧
    ∃ ν : Measure ℕ, IsProbabilityMeasure ν ∧ ν {0} = 0 ∧
      (∀ j : ℕ, Tendsto (fun n => (P[|{ω | 0 < gwGeneration V n ω}]).real
          {ω | gwGeneration V n ω = j}) atTop (𝓝 (ν.real {j}))) ∧
      (∀ f : ℕ → ℝ, (∃ C, ∀ j, |f j| ≤ C) →
        Integrable f ν ∧
        (∀ n, Integrable (fun ω => f (gwGeneration V n ω))
          (P[|{ω | 0 < gwGeneration V n ω}])) ∧
        Tendsto (fun n => ∫ ω, f (gwGeneration V n ω) ∂(P[|{ω | 0 < gwGeneration V n ω}]))
          atTop (𝓝 (∫ j, f j ∂ν))) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        gwPGF ν (gwPGF μ s) - 1 = galtonWatsonOffspringMean μ * (gwPGF ν s - 1) := by
  obtain ⟨-, hT1, hTae⟩ := hM.extinction_of_mean_le_one hμ hp01 hm.le
  -- almost sure convergence to `0`
  have hZ0 : ∀ᵐ ω ∂P, Tendsto (fun n => gwGeneration V n ω) atTop (𝓝 0) := by
    filter_upwards [hTae] with ω hω
    obtain ⟨n, hn⟩ := (gwExtinctionTime_lt_top_iff V ω).1 hω
    exact tendsto_nhds_of_eventually_eq (eventually_atTop.2 ⟨n, fun k hk =>
      gwGeneration_absorbed V hn k hk⟩)
  have hsurv : ∀ n, 0 < P.real {ω | 0 < gwGeneration V n ω} := fun n => by
    rw [gw_survival_prob hM n]
    exact sub_pos.2 (gw_iter_lt_one hp01 le_rfl zero_lt_one n)
  refine ⟨hT1, hZ0, hsurv, ?_⟩
  -- the conditional laws
  let A : ℕ → Set Ω := fun n => {ω | 0 < gwGeneration V n ω}
  have hA : ∀ n, MeasurableSet (A n) := gw_survival_measurable hM
  have hZ := gwGeneration_measurable hM.measurable
  have hPA : ∀ n, P (A n) ≠ 0 := fun n h => by
    have := hsurv n
    rw [measureReal_def, h, ENNReal.toReal_zero] at this
    exact lt_irrefl _ this
  have hcondP : ∀ n, IsProbabilityMeasure (P[|A n]) := fun n => cond_isProbabilityMeasure (hPA n)
  let law : ℕ → Measure ℕ := fun n => (P[|A n]).map (gwGeneration V n)
  have hlawP : ∀ n, IsProbabilityMeasure (law n) := fun n => by
    have := hcondP n
    infer_instance
  let a : ℕ → ℕ → ℝ := fun n j => (law n).real {j}
  have ha_eq : ∀ n j, a n j = (P[|A n]).real {ω | gwGeneration V n ω = j} := fun n j =>
    map_measureReal_apply (hZ n) (measurableSet_singleton j)
  have ha0 : ∀ n j, 0 ≤ a n j := fun n j => measureReal_nonneg
  have has : ∀ n, Summable (a n) := fun n => by
    have := hlawP n; exact (summable_measureReal_singleton_nat (law n)).1
  have ha1 : ∀ n, ∑' j, a n j = 1 := fun n => by
    have := hlawP n; exact (summable_measureReal_singleton_nat (law n)).2
  have hapgf : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∑' j, a n j * s ^ j = 1 - gwYaglomDefect μ n s := by
    intro n s hs
    have := hlawP n
    rw [← gw_cond_pgf hM hp01 n hs, ← gwPGF_eq_series (law n) hs, gwPGF,
      integral_map (hZ n).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  have hazero : ∀ n, a n 0 = 0 := by
    intro n
    rw [ha_eq, measureReal_def, cond_apply (hA n)]
    have : A n ∩ {ω | gwGeneration V n ω = 0} = ∅ := by
      ext ω; simp [A]; omega
    rw [this, measure_empty, mul_zero, ENNReal.toReal_zero]
  -- continuity theorem
  have hL : ∀ s ∈ Ico (0 : ℝ) 1, Tendsto (fun n => ∑' j, a n j * s ^ j) atTop
      (𝓝 (1 - gwYaglomLimitDefect μ s)) := fun s hs =>
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (gwYaglomDefect_tendsto hp01 hs)).congr
      fun n => (hapgf n s ⟨hs.1, hs.2.le⟩).symm
  obtain ⟨c, hc, hc0, hcs, hc1le, hcpgf⟩ :=
    pgf_limit_vector a ha0 has (fun n => (ha1 n).le) _ hL
  -- properness: `∑ c = 1`
  have hc1 : ∑' j, c j = 1 := by
    refine le_antisymm hc1le ?_
    have hlow : ∀ n, 1 - galtonWatsonOffspringMean μ ^ n ≤ ∑' j, c j := by
      intro n
      have hmem : (gwPGF μ)^[n] 0 ∈ Ico (0 : ℝ) 1 :=
        ⟨(gwPGF_iterate_mem μ ⟨le_rfl, zero_le_one⟩ n).1, gw_iter_lt_one hp01 le_rfl zero_lt_one n⟩
      rw [← gwYaglomLimitDefect_iter hp01 hμ hm.le n, ← hcpgf _ hmem]
      refine Summable.tsum_le_tsum (fun j => mul_le_of_le_one_right (hc0 j)
        (pow_le_one₀ hmem.1 hmem.2.le)) ?_ hcs
      exact Summable.of_nonneg_of_le (fun j => mul_nonneg (hc0 j) (pow_nonneg hmem.1 j))
        (fun j => mul_le_of_le_one_right (hc0 j) (pow_le_one₀ hmem.1 hmem.2.le)) hcs
    have hmpos := gw_mean_pos hp01 hμ
    have ht : Tendsto (fun n => 1 - galtonWatsonOffspringMean μ ^ n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hmpos.le hm)
    rw [sub_zero] at ht
    exact le_of_tendsto' ht hlow
  -- the limit law
  let ν : Measure ℕ := Measure.sum fun j => ENNReal.ofReal (c j) • Measure.dirac j
  have hνj : ∀ j, ν {j} = ENNReal.ofReal (c j) := by
    intro j
    simp only [ν, Measure.sum_apply _ (measurableSet_singleton j), Measure.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton j), indicator, mem_singleton_iff,
      Pi.one_apply, mul_ite, mul_one, mul_zero]
    rw [tsum_ite_eq]
  have hνP : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hc0 hcs, hc1, ENNReal.ofReal_one]
  have hνr : ∀ j, ν.real {j} = c j := fun j => by
    rw [measureReal_def, hνj, ENNReal.toReal_ofReal (hc0 j)]
  have hνpgf : ∀ s ∈ Ico (0 : ℝ) 1, gwPGF ν s = 1 - gwYaglomLimitDefect μ s := by
    intro s hs
    rw [gwPGF_eq_series ν ⟨hs.1, hs.2.le⟩]
    simp only [hνr]
    exact hcpgf s hs
  have hc0z : c 0 = 0 :=
    (tendsto_nhds_unique (hc 0) (by simp only [hazero]; exact tendsto_const_nhds))
  refine ⟨ν, hνP, by rw [hνj, hc0z, ENNReal.ofReal_zero], ?_, ?_, ?_⟩
  · intro j
    rw [hνr]
    exact (hc j).congr fun n => ha_eq n j
  · rintro f ⟨C, hf⟩
    have hfm : ∀ (ρ : Measure ℕ) [IsProbabilityMeasure ρ], Integrable f ρ := fun ρ _ =>
      (integrable_const C).mono' (measurable_of_countable f).aestronglyMeasurable
        (ae_of_all _ fun j => by rw [Real.norm_eq_abs]; exact hf j)
    refine ⟨hfm ν, fun n => ?_, ?_⟩
    · have := hcondP n
      exact (integrable_const C).mono' ((measurable_of_countable f).comp (hZ n)).aestronglyMeasurable
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hf _)
    · have hlaw : ∀ n, ∫ ω, f (gwGeneration V n ω) ∂(P[|A n]) = ∑' j, a n j * f j := by
        intro n
        have := hlawP n
        rw [← integral_map (hZ n).aemeasurable (measurable_of_countable f).aestronglyMeasurable,
          integral_countable (hfm (law n))]
        simp only [smul_eq_mul, a]
      have hlimit : ∫ j, f j ∂ν = ∑' j, c j * f j := by
        rw [integral_countable (hfm ν)]
        simp only [smul_eq_mul, hνr]
      rw [hlimit]
      exact (prob_vector_bounded_tendsto a c ha0 has ha1 hc0 hcs hc1 hc f C hf).congr
        fun n => (hlaw n).symm
  · intro s hs
    rcases hs.2.lt_or_eq with hs1 | rfl
    · have hgs : gwPGF μ s ∈ Ico (0 : ℝ) 1 :=
        ⟨(gwPGF_mem μ hs).1, gwPGF_lt_one hp01 hs.1 hs1⟩
      rw [hνpgf _ hgs, hνpgf _ ⟨hs.1, hs1⟩,
        gwYaglomLimitDefect_functional hp01 hμ hm.le ⟨hs.1, hs1⟩]
      ring
    · rw [gwPGF_one, gwPGF_one]; ring

end Model

end ProSto.Markov
