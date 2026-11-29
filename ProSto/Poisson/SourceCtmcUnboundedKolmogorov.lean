import ProSto.Poisson.SourceCtmcUnboundedSemigroup
import ProSto.Poisson.SourceCtmcMinimalKernelForward

/-! Kolmogorov equations for ch-poisson.tex lines 1901–1911, countable `E`, POSSIBLY UNBOUNDED
rates, under the section's standing non-explosion assumption. Everything is proved for the
minimal kernel `P̄` (which is the actual transition kernel, `SourceCtmcUnboundedSemigroup`):
continuity, backward equation (first-jump integral equation + FTC), forward equation
(last-jump integral equation; two-sided comparison of `∂_t P̄_t(x,y) + λ(y)P̄_t(x,y)` with the
in-rate `∑_z P̄_t(x,z)λ(z)P(z,y)`: Fatou-type bound from Chapman–Kolmogorov and the right
derivative at `0`, and a local bound from `P̄_r(x,x) ≥ e^{-λ(x)r}`), right derivative `Q` at `0`,
and minimality among nonnegative solutions of either system. -/

open MeasureTheory ProbabilityTheory Set Filter Classical
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedVariables false
noncomputable section
namespace ProSto.Poisson

variable {E : Type*} [Countable E]
variable (lam : E → ℝ) (K : E → E → ℝ≥0∞)

/-- Real entries of the minimal kernel. -/
def ctmcMinReal (t : ℝ) (x y : E) : ℝ := (ctmcMinKernel lam K t x y).toReal

/-- `h_x(t) = ∑_z K(x,z) P̄_t(z,y)` (real). -/
def ctmcJumpAvg (t : ℝ) (x y : E) : ℝ := (∑' z, K x z * ctmcMinKernel lam K t z y).toReal

variable (hlam : ∀ x, 0 < lam x) (hK : ∀ x, ∑' y, K x y ≤ 1)
include hlam hK

/-- Reflection `u = t - s` and passage to real integrals for a family bounded by one. -/
theorem ctmc_first_jump_toReal (f : E → ℝ → ℝ≥0∞) (hf : ∀ z, Measurable (f z))
    (hfb : ∀ z u, 0 ≤ u → f z u ≤ 1) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ s in Ioc 0 t, exponentialPDF (lam x) s * ∑' z, K x z * f z (t - s)).toReal =
      ∫ u in (0)..t, lam x * Real.exp (-(lam x * (t - u))) *
        (∑' z, K x z * f z u).toReal := by
  set H : ℝ → ℝ≥0∞ := fun u => ∑' z, K x z * f z u with hHdef
  have hHm : Measurable H := Measurable.ennreal_tsum fun z => measurable_const.mul (hf z)
  have hHb : ∀ u, 0 ≤ u → H u ≤ 1 := by
    intro u hu
    calc H u ≤ ∑' z, K x z * 1 := ENNReal.tsum_le_tsum fun z => by gcongr; exact hfb z u hu
      _ ≤ 1 := by simpa using hK x
  have h1 : ∫⁻ s in Ioc 0 t, exponentialPDF (lam x) s * H (t - s) =
      ∫⁻ u in Ico 0 t, ENNReal.ofReal (lam x * Real.exp (-(lam x * (t - u))) * (H u).toReal) := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ico,
      ← lintegral_sub_left_eq_self _ t]
    congr 1
    funext u
    simp only [indicator, mem_Ioc, mem_Ico, sub_sub_cancel]
    by_cases hu : 0 ≤ u ∧ u < t
    · have h2 : 0 < t - u ∧ t - u ≤ t := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [if_pos h2, if_pos hu, exponentialPDF_of_pos' h2.1]
      symm
      rw [ENNReal.ofReal_mul (by nlinarith [hlam x, Real.exp_pos (-(lam x * (t - u)))]),
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hHb u hu.1))]
    · have h2 : ¬ (0 < t - u ∧ t - u ≤ t) := fun h => hu ⟨by linarith [h.2], by linarith [h.1]⟩
      rw [if_neg h2, if_neg hu]
  rw [h1, intervalIntegral.integral_of_le ht, ← integral_Ico_eq_integral_Ioc,
    integral_eq_lintegral_of_nonneg_ae]
  · exact Eventually.of_forall fun u => mul_nonneg (mul_nonneg (hlam x).le (Real.exp_pos _).le)
      ENNReal.toReal_nonneg
  · exact (((measurable_const.mul ((Real.measurable_exp.comp
      (measurable_const.mul (measurable_const.sub measurable_id)).neg))).mul
      hHm.ennreal_toReal)).aestronglyMeasurable

theorem ctmcMinKernel_ne_top {t : ℝ} (ht : 0 ≤ t) (x y : E) : ctmcMinKernel lam K t x y ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (ctmcMinKernel_le_one lam K hlam hK ht x y)

theorem ctmcMinReal_nonneg (t : ℝ) (x y : E) : 0 ≤ ctmcMinReal lam K t x y := ENNReal.toReal_nonneg

theorem ctmcMinReal_le_one {t : ℝ} (ht : 0 ≤ t) (x y : E) : ctmcMinReal lam K t x y ≤ 1 := by
  unfold ctmcMinReal
  have := ctmcMinKernel_le_one lam K hlam hK ht x y
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)

theorem ctmcJumpAvg_bounds {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    0 ≤ ctmcJumpAvg lam K t x y ∧ ctmcJumpAvg lam K t x y ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  unfold ctmcJumpAvg
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one]
  calc ∑' z, K x z * ctmcMinKernel lam K t z y ≤ ∑' z, K x z * 1 :=
        ENNReal.tsum_le_tsum fun z => by gcongr; exact ctmcMinKernel_le_one lam K hlam hK ht z y
    _ ≤ 1 := by simpa using hK x

omit hlam hK in
theorem ctmcJumpAvg_measurable (x y : E) : Measurable (fun t => ctmcJumpAvg lam K t x y) :=
  (Measurable.ennreal_tsum fun z => measurable_const.mul
    (ctmcMinKernel_measurable lam K z y)).ennreal_toReal

/-- Backward integral equation in real form:
`P̄_t(x,y) = e^{-λ(x)t}(1_{x=y} + ∫_0^t λ(x)e^{λ(x)u} h_x(u) du)`. -/
theorem ctmcMinReal_backward {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    ctmcMinReal lam K t x y = Real.exp (-(lam x * t)) * ((if x = y then 1 else 0) +
      ∫ u in (0)..t, lam x * Real.exp (lam x * u) * ctmcJumpAvg lam K u x y) := by
  unfold ctmcMinReal
  rw [ctmcMinKernel_backward_integral, ENNReal.toReal_add]
  · rw [ctmc_first_jump_toReal lam K hlam hK (fun z u => ctmcMinKernel lam K u z y)
      (fun z => ctmcMinKernel_measurable lam K z y)
      (fun z u hu => ctmcMinKernel_le_one lam K hlam hK hu z y) x ht]
    rw [mul_add, ← intervalIntegral.integral_const_mul]
    congr 1
    · simp only [ctmcMinTerm_zero]
      split_ifs <;> simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    · refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [ctmcJumpAvg]
      rw [show -(lam x * (t - u)) = -(lam x * t) + lam x * u by ring, Real.exp_add]
      ring
  · simp only [ctmcMinTerm_zero]; split_ifs <;> simp
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top (by
      have := ctmcMinKernel_backward_integral lam K t x y
      have h1 := ctmcMinKernel_le_one lam K hlam hK ht x y
      rw [this] at h1
      exact le_trans le_add_self h1)

/-- The clamped integrand `u ↦ λ e^{λu} h(max u 0)` is locally integrable. -/
theorem ctmc_clamped_intervalIntegrable (x y : E) (a b : ℝ) :
    IntervalIntegrable (fun u => lam x * Real.exp (lam x * u) * ctmcJumpAvg lam K (max u 0) x y)
      volume a b := by
  have hcont : Continuous (fun u => lam x * Real.exp (lam x * u)) := by fun_prop
  refine (hcont.intervalIntegrable a b).mono_fun' ?_ (Eventually.of_forall fun u => ?_)
  · exact ((hcont.measurable.mul ((ctmcJumpAvg_measurable lam K x y).comp
      (measurable_id.max measurable_const)))).aestronglyMeasurable
  · obtain ⟨h0, h1⟩ := ctmcJumpAvg_bounds lam K hlam hK (le_max_right u 0) x y
    show ‖lam x * Real.exp (lam x * u) * ctmcJumpAvg lam K (max u 0) x y‖ ≤
      lam x * Real.exp (lam x * u)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hlam x).le (Real.exp_pos _).le),
      abs_of_nonneg h0]
    exact mul_le_of_le_one_right (mul_nonneg (hlam x).le (Real.exp_pos _).le) h1

/-- Each entry `t ↦ P̄_t(x,y)` is continuous on `[0,∞)`. -/
theorem ctmcMinReal_continuousOn (x y : E) :
    ContinuousOn (fun t => ctmcMinReal lam K t x y) (Ici 0) := by
  have hF : Continuous (fun t => Real.exp (-(lam x * t)) * ((if x = y then 1 else 0) +
      ∫ u in (0)..t, lam x * Real.exp (lam x * u) * ctmcJumpAvg lam K (max u 0) x y)) :=
    (by fun_prop : Continuous fun t => Real.exp (-(lam x * t))).mul (continuous_const.add
      (intervalIntegral.continuous_primitive (ctmc_clamped_intervalIntegrable lam K hlam hK x y) 0))
  refine hF.continuousOn.congr fun t ht => ?_
  rw [ctmcMinReal_backward lam K hlam hK ht x y]
  congr 2
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le ht] at hu
  simp only [max_eq_left hu.1]

/-- `h_x(t) = ∑_z K(x,z) P̄_t(z,y)` as a real series, for `t ≥ 0`. -/
theorem ctmcJumpAvg_eq_tsum {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    ctmcJumpAvg lam K t x y = ∑' z, (K x z).toReal * ctmcMinReal lam K t z y := by
  unfold ctmcJumpAvg ctmcMinReal
  rw [ENNReal.tsum_toReal_eq]
  · simp_rw [ENNReal.toReal_mul]
  · intro z
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.le_tsum z).trans (hK x))) (ctmcMinKernel_ne_top lam K hlam hK ht z y)

theorem ctmc_row_toReal_summable (x : E) : Summable (fun z => (K x z).toReal) :=
  ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hK x))

/-- `t ↦ h_x(t)` is continuous on `[0,∞)` (uniform convergence of the series). -/
theorem ctmcJumpAvg_continuousOn (x y : E) :
    ContinuousOn (fun t => ctmcJumpAvg lam K t x y) (Ici 0) := by
  refine (continuousOn_tsum (u := fun z => (K x z).toReal)
    (fun z => continuousOn_const.mul (ctmcMinReal_continuousOn lam K hlam hK z y))
    (ctmc_row_toReal_summable lam K hlam hK x) fun z t ht => ?_).congr fun t ht =>
      ctmcJumpAvg_eq_tsum lam K hlam hK ht x y
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg (show 0 ≤ ctmcMinReal lam K t z y from ENNReal.toReal_nonneg)]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (ctmcMinReal_le_one lam K hlam hK ht z y)

/-- Backward Kolmogorov equation, derivative form: for `t ≥ 0`,
`d/dt P̄_t(x,y) = λ(x)(h_x(t) - P̄_t(x,y))` within `[0,∞)`. -/
theorem ctmcMinReal_hasDerivWithinAt {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    HasDerivWithinAt (fun s => ctmcMinReal lam K s x y)
      (lam x * (ctmcJumpAvg lam K t x y - ctmcMinReal lam K t x y)) (Ici 0) t := by
  set hh : ℝ → ℝ := fun u => ctmcJumpAvg lam K (max u 0) x y with hhdef
  have hhc : Continuous hh := by
    have := ctmcJumpAvg_continuousOn lam K hlam hK x y
    exact this.comp_continuous (continuous_id.max continuous_const) fun u => le_max_right u 0
  set g : ℝ → ℝ := fun u => lam x * Real.exp (lam x * u) * hh u with hgdef
  have hgc : Continuous g := by
    simp only [hgdef]; exact (by fun_prop : Continuous fun u => lam x * Real.exp (lam x * u)).mul hhc
  set F : ℝ → ℝ := fun s => Real.exp (-(lam x * s)) * ((if x = y then 1 else 0) +
      ∫ u in (0)..s, g u) with hFdef
  have hEq : ∀ s ∈ Ici (0:ℝ), ctmcMinReal lam K s x y = F s := by
    intro s hs
    rw [ctmcMinReal_backward lam K hlam hK hs x y]
    simp only [hFdef]
    congr 2
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (show (0:ℝ) ≤ s from hs)] at hu
    simp only [hgdef, hhdef, max_eq_left hu.1]
  have hint : HasDerivAt (fun s => ∫ u in (0)..s, g u) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt
  have hexp : HasDerivAt (fun s => Real.exp (-(lam x * s))) (Real.exp (-(lam x * t)) * (-lam x)) t := by
    have := ((hasDerivAt_id t).const_mul (lam x)).neg.exp
    simpa using this
  have hFd : HasDerivAt F (Real.exp (-(lam x * t)) * (-lam x) * ((if x = y then 1 else 0) +
      ∫ u in (0)..t, g u) + Real.exp (-(lam x * t)) * g t) t :=
    hexp.mul ((hasDerivAt_const _ _).add hint) |>.congr_deriv (by simp only [Pi.add_apply]; ring)
  refine (hFd.hasDerivWithinAt.congr (fun s hs => hEq s hs) (hEq t ht)).congr_deriv ?_
  have hFt := hEq t ht
  simp only [hFdef] at hFt
  have hht : hh t = ctmcJumpAvg lam K t x y := by simp [hhdef, max_eq_left ht]
  simp only [hgdef, hht]
  rw [hFt]
  have : Real.exp (-(lam x * t)) * Real.exp (lam x * t) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination (lam x * ctmcJumpAvg lam K t x y) * this

/-- `∑_z Q(x,z) P̄_t(z,y) = λ(x)(h_x(t) - P̄_t(x,y))`, with summability. -/
theorem ctmc_backward_generator_sum {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    Summable (fun z => sourceCtmcGenerator lam K x z * ctmcMinReal lam K t z y) ∧
    ∑' z, sourceCtmcGenerator lam K x z * ctmcMinReal lam K t z y =
      lam x * (ctmcJumpAvg lam K t x y - ctmcMinReal lam K t x y) := by
  have hs1 : Summable (fun z => (K x z).toReal * ctmcMinReal lam K t z y) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun z => mul_le_of_le_one_right ENNReal.toReal_nonneg (ctmcMinReal_le_one lam K hlam hK ht z y))
      (ctmc_row_toReal_summable lam K hlam hK x)
  have hfun : (fun z => sourceCtmcGenerator lam K x z * ctmcMinReal lam K t z y) = fun z =>
      lam x * ((K x z).toReal * ctmcMinReal lam K t z y) -
        (if z = x then lam x * ctmcMinReal lam K t x y else 0) := by
    funext z
    unfold sourceCtmcGenerator
    by_cases hz : z = x
    · subst hz; simp; ring
    · simp [hz]; ring
  have hs2 : Summable (fun z => if z = x then lam x * ctmcMinReal lam K t x y else 0) :=
    (hasSum_ite_eq x _).summable
  rw [hfun]
  refine ⟨(hs1.mul_left _).sub hs2, ?_⟩
  rw [(hs1.mul_left _).tsum_sub hs2, tsum_mul_left, tsum_ite_eq,
    ← ctmcJumpAvg_eq_tsum lam K hlam hK ht x y]
  ring

omit hlam hK in
theorem ctmcMinReal_zero (x y : E) : ctmcMinReal lam K 0 x y = if x = y then 1 else 0 := by
  unfold ctmcMinReal
  rw [ctmcMinKernel_zero]
  split_ifs <;> simp

/-- Backward equation with the generator. -/
theorem ctmc_backward_hasDerivWithinAt {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    HasDerivWithinAt (fun s => ctmcMinReal lam K s x y)
      (∑' z, sourceCtmcGenerator lam K x z * ctmcMinReal lam K t z y) (Ici 0) t := by
  rw [(ctmc_backward_generator_sum lam K hlam hK ht x y).2]
  exact ctmcMinReal_hasDerivWithinAt lam K hlam hK ht x y

/-- Right derivative at `0`: `∂_{t=0^+} P̄_t(x,y) = Q(x,y)`. -/
theorem ctmc_right_derivative_zero (x y : E) :
    HasDerivWithinAt (fun s => ctmcMinReal lam K s x y) (sourceCtmcGenerator lam K x y) (Ici 0) 0 := by
  have h := ctmc_backward_hasDerivWithinAt lam K hlam hK le_rfl x y
  have hsum : ∑' z, sourceCtmcGenerator lam K x z * ctmcMinReal lam K 0 z y =
      sourceCtmcGenerator lam K x y := by
    simp_rw [ctmcMinReal_zero]
    rw [tsum_eq_single y (fun z hz => by simp [hz])]
    simp
  rwa [hsum] at h

omit hlam hK in
theorem tendsto_slope_right_of_hasDerivWithinAt {f : ℝ → ℝ} {f' t : ℝ}
    (h : HasDerivWithinAt f f' (Ici 0) t) (ht : 0 ≤ t) :
    Tendsto (fun s => (f (t + s) - f t) / s) (𝓝[>] 0) (𝓝 f') := by
  have h1 : HasDerivWithinAt f f' (Ici t) t := h.mono (Ici_subset_Ici.mpr ht)
  have h2 := hasDerivWithinAt_iff_tendsto_slope.mp h1
  rw [show Ici t \ {t} = Ioi t by ext s; simp [lt_iff_le_and_ne, eq_comm]] at h2
  have h3 : Tendsto (fun s => t + s) (𝓝[>] 0) (𝓝[>] t) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_const.add continuous_id : Continuous fun s : ℝ => t + s).tendsto' 0 t
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [mem_Ioi] at hs ⊢; linarith
  refine (h2.comp h3).congr' (Eventually.of_forall fun s => ?_)
  simp only [Function.comp, slope_def_field, add_sub_cancel_left]

/-- Real Chapman–Kolmogorov with summability. -/
theorem ctmcMinReal_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : E) :
    Summable (fun z => ctmcMinReal lam K s x z * ctmcMinReal lam K t z y) ∧
    ctmcMinReal lam K (t + s) x y = ∑' z, ctmcMinReal lam K s x z * ctmcMinReal lam K t z y := by
  have hfin : ∀ z, ctmcMinKernel lam K s x z * ctmcMinKernel lam K t z y ≠ ∞ := fun z =>
    ENNReal.mul_ne_top (ctmcMinKernel_ne_top lam K hlam hK hs x z)
      (ctmcMinKernel_ne_top lam K hlam hK ht z y)
  have htot : ∑' z, ctmcMinKernel lam K s x z * ctmcMinKernel lam K t z y ≠ ∞ := by
    rw [← ctmcMinKernel_add lam K hlam hs ht]; exact ctmcMinKernel_ne_top lam K hlam hK (by linarith) x y
  refine ⟨?_, ?_⟩
  · simp_rw [ctmcMinReal, ← ENNReal.toReal_mul]; exact ENNReal.summable_toReal htot
  · unfold ctmcMinReal
    rw [ctmcMinKernel_add lam K hlam hs ht, ENNReal.tsum_toReal_eq hfin]
    simp_rw [ENNReal.toReal_mul]

/-- The rate of jumps into `y` at time `t`: `g_x(t) = ∑_z P̄_t(x,z) λ(z) K(z,y)`. -/
def ctmcInRate (t : ℝ) (x y : E) : ℝ≥0∞ :=
  ∑' z, ctmcMinKernel lam K t x z * (ENNReal.ofReal (lam z) * K z y)

/-- Partial sums of the forward series are bounded by the derivative: for `t ≥ 0`,
`g_x(t) ≤ ∂_t P̄_t(x,y) + λ(y)P̄_t(x,y)`. -/
theorem ctmcInRate_le {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    ctmcInRate lam K t x y ≤ ENNReal.ofReal (lam x * (ctmcJumpAvg lam K t x y -
      ctmcMinReal lam K t x y) + lam y * ctmcMinReal lam K t x y) := by
  set D := lam x * (ctmcJumpAvg lam K t x y - ctmcMinReal lam K t x y)
  set p := fun u z w => ctmcMinReal lam K u z w
  -- right slopes
  have hD : Tendsto (fun s => (p (t + s) x y - p t x y) / s) (𝓝[>] 0) (𝓝 D) :=
    tendsto_slope_right_of_hasDerivWithinAt (ctmcMinReal_hasDerivWithinAt lam K hlam hK ht x y) ht
  have hQ : ∀ z, Tendsto (fun s => (p s z y - (if z = y then 1 else 0)) / s) (𝓝[>] 0)
      (𝓝 (sourceCtmcGenerator lam K z y)) := by
    intro z
    have := tendsto_slope_right_of_hasDerivWithinAt (ctmc_right_derivative_zero lam K hlam hK z y)
      le_rfl
    simpa [p, ctmcMinReal_zero] using this
  -- finite partial sums containing `y`
  have hfin : ∀ S : Finset E, y ∈ S →
      ∑ z ∈ S, p t x z * sourceCtmcGenerator lam K z y ≤ D := by
    intro S hyS
    have hlim : Tendsto (fun s => ∑ z ∈ S, p t x z * ((p s z y - (if z = y then 1 else 0)) / s))
        (𝓝[>] 0) (𝓝 (∑ z ∈ S, p t x z * sourceCtmcGenerator lam K z y)) :=
      tendsto_finset_sum _ fun z _ => (hQ z).const_mul _
    refine le_of_tendsto_of_tendsto hlim hD ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [mem_Ioi] at hs
    obtain ⟨hsum, hCK⟩ := ctmcMinReal_add lam K hlam hK ht hs.le x y
    simp_rw [mul_div_assoc', ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hs.le
    rw [show p (t + s) x y = ctmcMinReal lam K (s + t) x y by simp [p, add_comm], hCK]
    -- `∑_S p_t(x,z)(p_s(z,y) - δ) ≤ ∑' p_t(x,z)p_s(z,y) - p_t(x,y)`
    have h1 : ∑ z ∈ S, p t x z * (p s z y - (if z = y then 1 else 0)) =
        ∑ z ∈ S, p t x z * p s z y - p t x y := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' S y, if_pos hyS]
    rw [h1]
    have h2 : ∑ z ∈ S, p t x z * p s z y ≤
        ∑' z, ctmcMinReal lam K t x z * ctmcMinReal lam K s z y :=
      hsum.sum_le_tsum S fun z _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    linarith
  -- conclude
  unfold ctmcInRate
  have hterm : ∀ z, ctmcMinKernel lam K t x z * (ENNReal.ofReal (lam z) * K z y) =
      ENNReal.ofReal (p t x z * (lam z * (K z y).toReal)) := by
    intro z
    have hKf : K z y ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum y).trans (hK z))
    show _ = ENNReal.ofReal ((ctmcMinKernel lam K t x z).toReal * (lam z * (K z y).toReal))
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul (hlam z).le,
      ENNReal.ofReal_toReal hKf, ENNReal.ofReal_toReal (ctmcMinKernel_ne_top lam K hlam hK ht x z)]
  simp_rw [hterm]
  refine ENNReal.summable.tsum_le_of_sum_le fun S => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (f := fun z => p t x z * (lam z * (K z y).toReal))
    (fun z _ => mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (hlam z).le ENNReal.toReal_nonneg))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hS := hfin (insert y S) (Finset.mem_insert_self y S)
  have hmono : ∑ z ∈ S, p t x z * (lam z * (K z y).toReal) ≤
      ∑ z ∈ insert y S, p t x z * (lam z * (K z y).toReal) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert y S) fun z _ _ =>
      mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (hlam z).le ENNReal.toReal_nonneg)
  have hrel : ∑ z ∈ insert y S, p t x z * (lam z * (K z y).toReal) =
      ∑ z ∈ insert y S, p t x z * sourceCtmcGenerator lam K z y + lam y * p t x y := by
    have hite : ∑ z ∈ insert y S, p t x z * (lam z * (if y = z then 1 else 0)) =
        lam y * p t x y := by
      rw [Finset.sum_eq_single y (fun z _ hz => by simp [Ne.symm hz])
        (fun h => absurd (Finset.mem_insert_self y S) h)]
      simp only [ite_true, mul_one]; ring
    have hz : ∀ z, p t x z * sourceCtmcGenerator lam K z y = p t x z * (lam z * (K z y).toReal) -
        p t x z * (lam z * (if y = z then 1 else 0)) := by
      intro z; unfold sourceCtmcGenerator; ring
    rw [Finset.sum_congr rfl (fun z _ => hz z), Finset.sum_sub_distrib, hite]
    ring
  linarith

omit hK in
/-- `e^{-λ(x)r} g_x(t-r) ≤ g_x(t)` (Chapman–Kolmogorov, staying at `x` during `r`). -/
theorem ctmcInRate_lower {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (x y : E) :
    ENNReal.ofReal (Real.exp (-(lam x * r))) * ctmcInRate lam K (t - r) x y ≤
      ctmcInRate lam K t x y := by
  unfold ctmcInRate
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [← mul_assoc]
  gcongr
  have hCK := ctmcMinKernel_add lam K hlam hr (by linarith : 0 ≤ t - r) x z
  rw [show t - r + r = t by ring] at hCK
  rw [hCK]
  calc ENNReal.ofReal (Real.exp (-(lam x * r))) * ctmcMinKernel lam K (t - r) x z
      ≤ ctmcMinKernel lam K r x x * ctmcMinKernel lam K (t - r) x z := by
        gcongr
        have := ENNReal.le_tsum (f := fun n => ctmcMinTerm lam K n r x x) 0
        simpa [ctmcMinKernel, ctmcMinTerm_zero] using this
    _ ≤ ∑' w, ctmcMinKernel lam K r x w * ctmcMinKernel lam K (t - r) w z :=
        ENNReal.le_tsum (f := fun w => ctmcMinKernel lam K r x w * ctmcMinKernel lam K (t - r) w z) x

omit hK in
/-- Forward integral equation in the form `e^{λ(y)u}P̄_u(x,y) = 1_{x=y} + ∫_{(0,u]} g_x(v)e^{λ(y)v}dv`. -/
theorem ctmc_forward_integral_exp {u : ℝ} (hu : 0 ≤ u) (x y : E) :
    ENNReal.ofReal (Real.exp (lam y * u)) * ctmcMinKernel lam K u x y =
      (if x = y then 1 else 0) +
        ∫⁻ v in Ioc 0 u, ctmcInRate lam K v x y * ENNReal.ofReal (Real.exp (lam y * v)) := by
  rw [ctmcMinKernel_forward_integral lam K hlam hu x y, mul_add]
  congr 1
  · simp only [ctmcMinTerm_zero]
    split_ifs with h
    · subst h
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
    · simp
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
    unfold ctmcInRate ctmcLastWeight
    rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    have : ENNReal.ofReal (Real.exp (lam y * u)) * ENNReal.ofReal (Real.exp (-(lam y * (u - v)))) =
        ENNReal.ofReal (Real.exp (lam y * v)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    calc ENNReal.ofReal (Real.exp (lam y * u)) * (ctmcMinKernel lam K v x z *
          (ENNReal.ofReal (lam z) * K z y * ENNReal.ofReal (Real.exp (-(lam y * (u - v))))))
        = ctmcMinKernel lam K v x z * (ENNReal.ofReal (lam z) * K z y) *
            (ENNReal.ofReal (Real.exp (lam y * u)) *
              ENNReal.ofReal (Real.exp (-(lam y * (u - v))))) := by ring
      _ = _ := by rw [this]

/-- For `t > 0`, `∂_t P̄_t(x,y) + λ(y)P̄_t(x,y)` is nonnegative and bounded by `g_x(t)`. -/
theorem ctmcInRate_ge {t : ℝ} (ht : 0 < t) (x y : E) :
    0 ≤ lam x * (ctmcJumpAvg lam K t x y - ctmcMinReal lam K t x y) +
        lam y * ctmcMinReal lam K t x y ∧
      ENNReal.ofReal (lam x * (ctmcJumpAvg lam K t x y - ctmcMinReal lam K t x y) +
        lam y * ctmcMinReal lam K t x y) ≤ ctmcInRate lam K t x y := by
  set D := lam x * (ctmcJumpAvg lam K t x y - ctmcMinReal lam K t x y)
  set Φ : ℝ → ℝ := fun u => Real.exp (lam y * u) * ctmcMinReal lam K u x y with hΦ
  set J : ℝ → ℝ≥0∞ := fun u =>
    ∫⁻ v in Ioc 0 u, ctmcInRate lam K v x y * ENNReal.ofReal (Real.exp (lam y * v)) with hJ
  have hΦJ : ∀ u, 0 ≤ u → ENNReal.ofReal (Φ u) = (if x = y then 1 else 0) + J u := by
    intro u hu
    rw [← ctmc_forward_integral_exp lam K hlam hu x y, hΦ]
    simp only [ctmcMinReal]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_toReal (ctmcMinKernel_ne_top lam K hlam hK hu x y)]
  have hΦnn : ∀ u, 0 ≤ Φ u := fun u => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  -- derivative of `Φ` at `t`
  have hpd : HasDerivAt (fun s => ctmcMinReal lam K s x y) D t :=
    (ctmcMinReal_hasDerivWithinAt lam K hlam hK ht.le x y).hasDerivAt (Ici_mem_nhds ht)
  have hexp : HasDerivAt (fun s => Real.exp (lam y * s)) (Real.exp (lam y * t) * lam y) t := by
    simpa using ((hasDerivAt_id t).const_mul (lam y)).exp
  have hΦd : HasDerivAt Φ (Real.exp (lam y * t) * (D + lam y * ctmcMinReal lam K t x y)) t :=
    (hexp.mul hpd).congr_deriv (by ring)
  have hslope := hΦd.tendsto_slope_zero_left
  -- monotonicity of `J` and the local bound
  have hJmono : ∀ a b, a ≤ b → J a ≤ J b := fun a b hab =>
    lintegral_mono_set (Ioc_subset_Ioc_right hab)
  have hpos : 0 ≤ Real.exp (lam y * t) * (D + lam y * ctmcMinReal lam K t x y) := by
    refine ge_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsLT (show -t < 0 by linarith)] with s hs
    have h1 : ENNReal.ofReal (Φ (t + s)) ≤ ENNReal.ofReal (Φ t) := by
      rw [hΦJ _ (by linarith [hs.1]), hΦJ _ ht.le]
      gcongr
      exact hJmono _ _ (by linarith [hs.2])
    have h2 := (ENNReal.ofReal_le_ofReal_iff (hΦnn t)).mp h1
    simp only [smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hs.2.le) (by linarith)
  have hB : 0 ≤ D + lam y * ctmcMinReal lam K t x y :=
    (mul_nonneg_iff_of_pos_left (Real.exp_pos (lam y * t))).mp hpos
  refine ⟨hB, ?_⟩
  by_cases hinf : ctmcInRate lam K t x y = ∞
  · rw [hinf]; exact le_top
  set G := (ctmcInRate lam K t x y).toReal with hGdef
  have hGr : ctmcInRate lam K t x y = ENNReal.ofReal G := (ENNReal.ofReal_toReal hinf).symm
  -- the local bound on `(t-ε, t]`
  have hbound : ∀ ε, 0 < ε → ε ≤ t →
      Φ t ≤ Φ (t - ε) + G * ε * Real.exp (lam x * ε) * Real.exp (lam y * t) := by
    intro ε hε hεt
    have hsplit : J t = J (t - ε) + ∫⁻ v in Ioc (t - ε) t,
        ctmcInRate lam K v x y * ENNReal.ofReal (Real.exp (lam y * v)) := by
      simp only [hJ]
      rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
        Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)]
    have hloc : ∫⁻ v in Ioc (t - ε) t,
        ctmcInRate lam K v x y * ENNReal.ofReal (Real.exp (lam y * v)) ≤
        ENNReal.ofReal (G * ε * Real.exp (lam x * ε) * Real.exp (lam y * t)) := by
      calc ∫⁻ v in Ioc (t - ε) t, ctmcInRate lam K v x y * ENNReal.ofReal (Real.exp (lam y * v))
          ≤ ∫⁻ v in Ioc (t - ε) t,
              ENNReal.ofReal (G * Real.exp (lam x * ε) * Real.exp (lam y * t)) := by
            refine setLIntegral_mono measurable_const fun v hv => ?_
            have hr := ctmcInRate_lower lam K hlam (r := t - v) (t := t) (by linarith [hv.2])
              (by linarith [hv.1, hε]) x y
            rw [show t - (t - v) = v by ring, hGr] at hr
            have hv' : ctmcInRate lam K v x y ≤
                ENNReal.ofReal (G * Real.exp (lam x * (t - v))) := by
              have h1 : ENNReal.ofReal (Real.exp (lam x * (t - v))) *
                  ENNReal.ofReal (Real.exp (-(lam x * (t - v)))) = 1 := by
                rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
              calc ctmcInRate lam K v x y
                  = ENNReal.ofReal (Real.exp (lam x * (t - v))) *
                      (ENNReal.ofReal (Real.exp (-(lam x * (t - v)))) * ctmcInRate lam K v x y) := by
                    rw [← mul_assoc, h1, one_mul]
                _ ≤ ENNReal.ofReal (Real.exp (lam x * (t - v))) * ENNReal.ofReal G := by gcongr
                _ = ENNReal.ofReal (G * Real.exp (lam x * (t - v))) := by
                    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
            have hGnn : 0 ≤ G := ENNReal.toReal_nonneg
            calc ctmcInRate lam K v x y * ENNReal.ofReal (Real.exp (lam y * v))
                ≤ ENNReal.ofReal (G * Real.exp (lam x * (t - v))) *
                    ENNReal.ofReal (Real.exp (lam y * v)) := by gcongr
              _ = ENNReal.ofReal (G * Real.exp (lam x * (t - v)) * Real.exp (lam y * v)) := by
                  rw [← ENNReal.ofReal_mul (mul_nonneg hGnn (Real.exp_pos _).le)]
              _ ≤ ENNReal.ofReal (G * Real.exp (lam x * ε) * Real.exp (lam y * t)) := by
                  refine ENNReal.ofReal_le_ofReal ?_
                  have e1 : Real.exp (lam x * (t - v)) ≤ Real.exp (lam x * ε) :=
                    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hv.1]) (hlam x).le)
                  have e2 : Real.exp (lam y * v) ≤ Real.exp (lam y * t) :=
                    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 (hlam y).le)
                  have := mul_le_mul e1 e2 (Real.exp_pos _).le (Real.exp_pos _).le
                  nlinarith [mul_le_mul_of_nonneg_left this hGnn]
        _ = ENNReal.ofReal (G * ε * Real.exp (lam x * ε) * Real.exp (lam y * t)) := by
            rw [setLIntegral_const, Real.volume_Ioc, show t - (t - ε) = ε by ring,
              ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
                (Real.exp_pos _).le) (Real.exp_pos _).le)]
            congr 1; ring
    have h1 : ENNReal.ofReal (Φ t) ≤
        ENNReal.ofReal (Φ (t - ε) + G * ε * Real.exp (lam x * ε) * Real.exp (lam y * t)) := by
      rw [hΦJ t ht.le, hsplit, ENNReal.ofReal_add (hΦnn _) (by positivity),
        hΦJ (t - ε) (by linarith), add_assoc]
      gcongr
    exact (ENNReal.ofReal_le_ofReal_iff (by have := hΦnn (t - ε); positivity)).mp h1
  -- pass to the limit
  have hlimR : Tendsto (fun s : ℝ => G * Real.exp (lam x * (-s)) * Real.exp (lam y * t))
      (𝓝[<] 0) (𝓝 (G * Real.exp (lam y * t))) := by
    have hc : Continuous (fun s : ℝ => G * Real.exp (lam x * (-s)) * Real.exp (lam y * t)) := by
      fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio 0))
    simpa using this
  have hle : Real.exp (lam y * t) * (D + lam y * ctmcMinReal lam K t x y) ≤
      G * Real.exp (lam y * t) := by
    refine le_of_tendsto_of_tendsto hslope hlimR ?_
    filter_upwards [Ioo_mem_nhdsLT (show -t < 0 by linarith)] with s hs
    have hb := hbound (-s) (by linarith [hs.2]) (by linarith [hs.1])
    rw [show t - -s = t + s by ring] at hb
    simp only [smul_eq_mul]
    have hsneg : s < 0 := hs.2
    rw [inv_mul_eq_div, div_le_iff_of_neg hsneg]
    nlinarith [hb]
  rw [hGr]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Real.exp_pos (lam y * t)
  nlinarith [hle]

/-- Forward Kolmogorov equation (no rate bound): for `t ≥ 0` the series
`∑_z P̄_t(x,z)Q(z,y)` is summable and is the derivative of `s ↦ P̄_s(x,y)` within `[0,∞)`. -/
theorem ctmc_forward_hasDerivWithinAt {t : ℝ} (ht : 0 ≤ t) (x y : E) :
    Summable (fun z => ctmcMinReal lam K t x z * sourceCtmcGenerator lam K z y) ∧
    HasDerivWithinAt (fun s => ctmcMinReal lam K s x y)
      (∑' z, ctmcMinReal lam K t x z * sourceCtmcGenerator lam K z y) (Ici 0) t := by
  rcases ht.eq_or_lt with h0 | hpos
  · subst h0
    have hfun : (fun z => ctmcMinReal lam K 0 x z * sourceCtmcGenerator lam K z y) =
        fun z => if z = x then sourceCtmcGenerator lam K x y else 0 := by
      funext z; rw [ctmcMinReal_zero]; by_cases h : z = x
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [hfun, tsum_ite_eq]
    exact ⟨(hasSum_ite_eq x _).summable, ctmc_right_derivative_zero lam K hlam hK x y⟩
  · set D := lam x * (ctmcJumpAvg lam K t x y - ctmcMinReal lam K t x y)
    set B := D + lam y * ctmcMinReal lam K t x y
    obtain ⟨hB, hge⟩ := ctmcInRate_ge lam K hlam hK hpos x y
    have heq : ctmcInRate lam K t x y = ENNReal.ofReal B :=
      le_antisymm (ctmcInRate_le lam K hlam hK hpos.le x y) hge
    set a : E → ℝ := fun z => ctmcMinReal lam K t x z * (lam z * (K z y).toReal) with ha
    have hterm : ∀ z, ctmcMinKernel lam K t x z * (ENNReal.ofReal (lam z) * K z y) =
        ENNReal.ofReal (a z) := by
      intro z
      have hKf : K z y ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum y).trans (hK z))
      show _ = ENNReal.ofReal ((ctmcMinKernel lam K t x z).toReal * (lam z * (K z y).toReal))
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_mul (hlam z).le,
        ENNReal.ofReal_toReal hKf,
        ENNReal.ofReal_toReal (ctmcMinKernel_ne_top lam K hlam hK hpos.le x z)]
    have hann : ∀ z, 0 ≤ a z := fun z =>
      mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (hlam z).le ENNReal.toReal_nonneg)
    have htot : ∑' z, ENNReal.ofReal (a z) = ENNReal.ofReal B := by
      rw [← heq]; unfold ctmcInRate; simp_rw [hterm]
    have hsa : Summable a := by
      have := ENNReal.summable_toReal (f := fun z => ENNReal.ofReal (a z))
        (by rw [htot]; exact ENNReal.ofReal_ne_top)
      simpa [ENNReal.toReal_ofReal (hann _)] using this
    have hta : ∑' z, a z = B := by
      have := ENNReal.tsum_toReal_eq (f := fun z => ENNReal.ofReal (a z))
        (fun z => ENNReal.ofReal_ne_top)
      rw [htot, ENNReal.toReal_ofReal hB] at this
      simpa [ENNReal.toReal_ofReal (hann _)] using this.symm
    have hfun : (fun z => ctmcMinReal lam K t x z * sourceCtmcGenerator lam K z y) =
        fun z => a z - (if z = y then lam y * ctmcMinReal lam K t x y else 0) := by
      funext z
      simp only [ha, sourceCtmcGenerator]
      by_cases h : z = y
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    have hs2 : Summable (fun z => if z = y then lam y * ctmcMinReal lam K t x y else 0) :=
      (hasSum_ite_eq y _).summable
    rw [hfun]
    refine ⟨hsa.sub hs2, ?_⟩
    rw [hsa.tsum_sub hs2, tsum_ite_eq, hta]
    convert ctmcMinReal_hasDerivWithinAt lam K hlam hK ht x y using 1
    simp only [B]; ring

omit hlam hK in
/-- A nonnegative-source linear ODE `f' = k - c f` on `[0,∞)` integrates to
`e^{ct}f(t) = f(0) + ∫_{(0,t]} e^{cu}k(u)du` (the integrand being integrable). -/
theorem ode_exp_integral (f k : ℝ → ℝ) (c : ℝ) (hk : ∀ t, 0 ≤ t → 0 ≤ k t)
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (k t - c * f t) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u => Real.exp (c * u) * k u) (Ioc 0 t) ∧
    Real.exp (c * t) * f t = f 0 + ∫ u in Ioc 0 t, Real.exp (c * u) * k u := by
  set φ : ℝ → ℝ := fun u => Real.exp (c * u) * f u with hφ
  have hφd : ∀ u, 0 ≤ u → HasDerivWithinAt φ (Real.exp (c * u) * k u) (Ici 0) u := by
    intro u hu
    have hexp : HasDerivWithinAt (fun s => Real.exp (c * s)) (Real.exp (c * u) * c) (Ici 0) u := by
      simpa using (((hasDerivAt_id u).const_mul c).exp).hasDerivWithinAt
    exact (hexp.mul (hf u hu)).congr_deriv (by ring)
  have hcont : ContinuousOn φ (Icc 0 t) := fun u hu =>
    ((hφd u hu.1).continuousWithinAt).mono Icc_subset_Ici_self
  have hderiv : ∀ u ∈ Ioo 0 t, HasDerivAt φ (Real.exp (c * u) * k u) u := fun u hu =>
    (hφd u hu.1.le).hasDerivAt (Ici_mem_nhds hu.1)
  have hint : IntegrableOn (fun u => Real.exp (c * u) * k u) (Ioc 0 t) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv fun u hu =>
      mul_nonneg (Real.exp_pos _).le (hk u hu.1.le)
  refine ⟨hint, ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont
    (fun u hu => (hderiv u hu).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hint)
  rw [intervalIntegral.integral_of_le ht] at hftc
  rw [hftc]
  simp [hφ]

omit hlam hK in
/-- `ENNReal` form of `ode_exp_integral`, after multiplication by `e^{-ct}`. -/
theorem ode_exp_lintegral (f k : ℝ → ℝ) (c : ℝ) (hk : ∀ t, 0 ≤ t → 0 ≤ k t)
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (k t - c * f t) (Ici 0) t) (hf0 : 0 ≤ f 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (f t) = ENNReal.ofReal (Real.exp (-(c * t)) * f 0) +
      ∫⁻ u in Ioc 0 t, ENNReal.ofReal (Real.exp (-(c * (t - u))) * k u) := by
  obtain ⟨hint, heq⟩ := ode_exp_integral f k c hk hf ht
  have hft : f t = Real.exp (-(c * t)) * f 0 +
      ∫ u in Ioc 0 t, Real.exp (-(c * (t - u))) * k u := by
    have h1 : f t = Real.exp (-(c * t)) * (Real.exp (c * t) * f t) := by
      rw [← mul_assoc, ← Real.exp_add]; simp
    rw [h1, heq, mul_add, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint' : IntegrableOn (fun u => Real.exp (-(c * (t - u))) * k u) (Ioc 0 t) := by
    have h2 : IntegrableOn (fun u => Real.exp (-(c * t)) * (Real.exp (c * u) * k u)) (Ioc 0 t) :=
      Integrable.const_mul hint (Real.exp (-(c * t)))
    refine h2.congr_fun (fun u _ => ?_) measurableSet_Ioc
    show Real.exp (-(c * t)) * (Real.exp (c * u) * k u) = _
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hft, ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le hf0)
    (setIntegral_nonneg measurableSet_Ioc fun u hu =>
      mul_nonneg (Real.exp_pos _).le (hk u hu.1.le)),
    ofReal_integral_eq_lintegral_ofReal hint'
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
        mul_nonneg (Real.exp_pos _).le (hk u hu.1.le))]

omit hlam hK in
theorem lintegral_Ioc_reflect (F : ℝ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ s in Ioc 0 t, F s = ∫⁻ u in Ioc 0 t, F (t - u) := by
  rw [← setLIntegral_congr (Ico_ae_eq_Ioc (a := (0:ℝ)) (b := t)),
    ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ico,
    ← lintegral_sub_left_eq_self _ t]
  congr 1
  funext u
  simp only [indicator, mem_Ioc, mem_Ico, sub_sub_cancel]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Minimality for the backward system: every nonnegative solution `R` of
`R_0 = I`, `d/dt R_t = Q R_t` on `[0,∞)` dominates `P̄`. -/
theorem ctmc_backward_minimal (R : ℝ → E → E → ℝ)
    (hR0 : ∀ x y, R 0 x y = if x = y then 1 else 0)
    (hRnn : ∀ t, 0 ≤ t → ∀ x y, 0 ≤ R t x y)
    (hR : ∀ t, 0 ≤ t → ∀ x y, Summable (fun z => sourceCtmcGenerator lam K x z * R t z y) ∧
      HasDerivWithinAt (fun s => R s x y) (∑' z, sourceCtmcGenerator lam K x z * R t z y) (Ici 0) t) :
    ∀ t, 0 ≤ t → ∀ x y, ctmcMinReal lam K t x y ≤ R t x y := by
  -- integral inequality for `R`
  have hsumK : ∀ t, 0 ≤ t → ∀ x y, Summable (fun z => (K x z).toReal * R t z y) ∧
      ∑' z, sourceCtmcGenerator lam K x z * R t z y =
        lam x * ∑' z, (K x z).toReal * R t z y - lam x * R t x y := by
    intro t ht x y
    have hfun : (fun z => (K x z).toReal * R t z y) = fun z =>
        (sourceCtmcGenerator lam K x z * R t z y) / lam x + (if z = x then R t x y else 0) := by
      funext z
      unfold sourceCtmcGenerator
      have := (hlam x).ne'
      by_cases hz : z = x
      · subst hz; simp; field_simp; ring
      · simp [hz]; field_simp
    have hs := ((hR t ht x y).1.div_const (lam x)).add (hasSum_ite_eq x (R t x y)).summable
    rw [hfun]
    refine ⟨hs, ?_⟩
    rw [((hR t ht x y).1.div_const (lam x)).tsum_add (hasSum_ite_eq x (R t x y)).summable,
      tsum_ite_eq, tsum_div_const]
    have := (hlam x).ne'
    field_simp
    ring
  have hRint : ∀ t, 0 ≤ t → ∀ x y, ENNReal.ofReal (R t x y) =
      ctmcMinTerm lam K 0 t x y + ∫⁻ s in Ioc 0 t,
        exponentialPDF (lam x) s * ∑' z, K x z * ENNReal.ofReal (R (t - s) z y) := by
    intro t ht x y
    have h := ode_exp_lintegral (fun s => R s x y) (fun s => lam x * ∑' z, (K x z).toReal * R s z y)
      (lam x) (fun s hs => mul_nonneg (hlam x).le (tsum_nonneg fun z =>
        mul_nonneg ENNReal.toReal_nonneg (hRnn s hs z y)))
      (fun s hs => by
        have := (hR s hs x y).2
        rw [(hsumK s hs x y).2] at this
        exact this) (hRnn 0 le_rfl x y) ht
    rw [h, hR0]
    congr 1
    · simp only [ctmcMinTerm_zero]; split_ifs <;> simp
    · rw [lintegral_Ioc_reflect _ t]
      refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have htu : 0 ≤ t - u := by linarith [hu.2]
      rw [exponentialPDF_of_pos' hu.1, sub_sub_cancel,
        show Real.exp (-(lam x * u)) * (lam x * ∑' z, (K x z).toReal * R (t - u) z y) =
          (lam x * Real.exp (-(lam x * u))) * ∑' z, (K x z).toReal * R (t - u) z y by ring,
        ENNReal.ofReal_mul (mul_nonneg (hlam x).le (Real.exp_pos _).le),
        ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg ENNReal.toReal_nonneg (hRnn _ htu z y))
          (hsumK _ htu x y).1]
      congr 1
      refine tsum_congr fun z => ?_
      have hKf : K x z ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum z).trans (hK x))
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hKf]
  -- induction on the number of jumps
  have key : ∀ N : ℕ, ∀ t, 0 ≤ t → ∀ x y,
      ∑ n ∈ Finset.range N, ctmcMinTerm lam K n t x y ≤ ENNReal.ofReal (R t x y) := by
    intro N
    induction N with
    | zero => intro t _ x y; simp
    | succ N ih =>
      intro t ht x y
      rw [Finset.sum_range_succ', add_comm, hRint t ht x y]
      gcongr
      simp_rw [ctmcMinTerm_succ]
      have hm : ∀ n, Measurable (fun s => exponentialPDF (lam x) s *
          ∑' z, K x z * ctmcMinTerm lam K n (t - s) z y) :=
        fun n => ctmcMinTerm_integrand_measurable lam K n x y t
      rw [← lintegral_finsetSum _ (fun n _ => hm n)]
      refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
      rw [← Finset.mul_sum]
      gcongr
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      refine ENNReal.tsum_le_tsum fun z => ?_
      rw [← Finset.mul_sum]
      gcongr
      exact ih (t - s) (by linarith [hs.2]) z y
  intro t ht x y
  have hle : ctmcMinKernel lam K t x y ≤ ENNReal.ofReal (R t x y) := by
    unfold ctmcMinKernel
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun N => key N t ht x y
  exact ENNReal.toReal_le_of_le_ofReal (hRnn t ht x y) hle

/-- Minimality for the forward system: every nonnegative solution `R` of
`R_0 = I`, `d/dt R_t = R_t Q` on `[0,∞)` dominates `P̄`. -/
theorem ctmc_forward_minimal (R : ℝ → E → E → ℝ)
    (hR0 : ∀ x y, R 0 x y = if x = y then 1 else 0)
    (hRnn : ∀ t, 0 ≤ t → ∀ x y, 0 ≤ R t x y)
    (hR : ∀ t, 0 ≤ t → ∀ x y, Summable (fun z => R t x z * sourceCtmcGenerator lam K z y) ∧
      HasDerivWithinAt (fun s => R s x y) (∑' z, R t x z * sourceCtmcGenerator lam K z y) (Ici 0) t) :
    ∀ t, 0 ≤ t → ∀ x y, ctmcMinReal lam K t x y ≤ R t x y := by
  have hsumF : ∀ t, 0 ≤ t → ∀ x y, Summable (fun z => R t x z * (lam z * (K z y).toReal)) ∧
      ∑' z, R t x z * sourceCtmcGenerator lam K z y =
        ∑' z, R t x z * (lam z * (K z y).toReal) - lam y * R t x y := by
    intro t ht x y
    have hfun : (fun z => R t x z * (lam z * (K z y).toReal)) = fun z =>
        R t x z * sourceCtmcGenerator lam K z y + (if z = y then lam y * R t x y else 0) := by
      funext z
      unfold sourceCtmcGenerator
      by_cases hz : z = y
      · subst hz; simp; ring
      · simp [hz, Ne.symm hz]
    have hs := (hR t ht x y).1.add (hasSum_ite_eq y (lam y * R t x y)).summable
    rw [hfun]
    refine ⟨hs, ?_⟩
    rw [(hR t ht x y).1.tsum_add (hasSum_ite_eq y (lam y * R t x y)).summable, tsum_ite_eq]
    ring
  have hRint : ∀ t, 0 ≤ t → ∀ x y, ENNReal.ofReal (R t x y) =
      ctmcMinTerm lam K 0 t x y + ∫⁻ u in Ioc 0 t,
        ∑' z, ENNReal.ofReal (R u x z) * ctmcLastWeight lam K z y (t - u) := by
    intro t ht x y
    have h := ode_exp_lintegral (fun s => R s x y)
      (fun s => ∑' z, R s x z * (lam z * (K z y).toReal)) (lam y)
      (fun s hs => tsum_nonneg fun z =>
        mul_nonneg (hRnn s hs x z) (mul_nonneg (hlam z).le ENNReal.toReal_nonneg))
      (fun s hs => by
        have := (hR s hs x y).2
        rw [(hsumF s hs x y).2] at this
        exact this) (hRnn 0 le_rfl x y) ht
    rw [h, hR0]
    congr 1
    · simp only [ctmcMinTerm_zero]; split_ifs with hxy
      · subst hxy; simp
      · simp
    · refine setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hu0 : 0 ≤ u := hu.1.le
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (hRnn u hu0 x z)
          (mul_nonneg (hlam z).le ENNReal.toReal_nonneg)) (hsumF u hu0 x y).1,
        ← ENNReal.tsum_mul_left]
      refine tsum_congr fun z => ?_
      have hKf : K z y ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top ((ENNReal.le_tsum y).trans (hK z))
      rw [ENNReal.ofReal_mul (hRnn u hu0 x z), ENNReal.ofReal_mul (hlam z).le,
        ENNReal.ofReal_toReal hKf, ctmcLastWeight]
      ring
  have key : ∀ N : ℕ, ∀ t, 0 ≤ t → ∀ x y,
      ∑ n ∈ Finset.range N, ctmcMinTerm lam K n t x y ≤ ENNReal.ofReal (R t x y) := by
    intro N
    induction N with
    | zero => intro t _ x y; simp
    | succ N ih =>
      intro t ht x y
      rw [Finset.sum_range_succ', add_comm, hRint t ht x y]
      gcongr
      simp_rw [ctmcMinTerm_last lam K hlam _ t ht x y]
      have hm : ∀ n, Measurable (fun u => ∑' z, ctmcMinTerm lam K n u x z *
          ctmcLastWeight lam K z y (t - u)) := fun n => Measurable.ennreal_tsum fun z =>
        (ctmcMinTerm_measurable lam K n x z).mul
          ((ctmcLastWeight_measurable lam K z y).comp (measurable_const.sub measurable_id))
      rw [← lintegral_finsetSum _ (fun n _ => hm n)]
      refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      refine ENNReal.tsum_le_tsum fun z => ?_
      rw [← Finset.sum_mul]
      gcongr
      exact ih u hu.1.le x z
  intro t ht x y
  have hle : ctmcMinKernel lam K t x y ≤ ENNReal.ofReal (R t x y) := by
    unfold ctmcMinKernel
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun N => key N t ht x y
  exact ENNReal.toReal_le_of_le_ofReal (hRnn t ht x y) hle

omit hlam hK

/-! ### Source endpoints for the actual chain -/

section Endpoints
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E]
open SourceCtmcOriginalConstruction

/-- The real transition entries of the actual chain: at charged states they are the
conditional probabilities `ℙ(X_t = y | X_0 = x)`. -/
theorem source_ctmc_unbounded_real_kernel (C : SourceCtmcOriginalConstruction Ω E)
    (t : ℝ≥0) (x y : E) (hx : C.chain.initialLaw x ≠ 0) :
    (C.transitionKernel t x y).toReal = ctmcMinReal C.rate C.chain.transition t x y := by
  rw [ctmc_transitionKernel_eq_minKernel C t x y hx]; rfl

/-- ch-poisson.tex 1901–1908 (`Équations de Kolmogorov rétrograde et progressive`), for
possibly unbounded rates under non-explosion: for all `x, y`, `t ↦ P_t(x,y)` (the transition
kernel of the actual chain, `= ℙ(X_t = y | X_0 = x)` at charged `x`) is differentiable on `ℝ_+`
(derivative within `[0,∞)`, in particular on the right at `0`, and a genuine derivative at
`t > 0`), and solves both `d/dt P_t(x,y) = (Q P_t)(x,y)` and `d/dt P_t(x,y) = (P_t Q)(x,y)`,
both countable series being summable. -/
theorem source_ctmc_unbounded_kolmogorov (C : SourceCtmcOriginalConstruction Ω E) :
    (∀ (t : ℝ≥0) (x y : E), C.chain.initialLaw x ≠ 0 →
      (C.transitionKernel t x y).toReal = ctmcMinReal C.rate C.chain.transition t x y) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ x y : E,
      Summable (fun z => C.generator x z * ctmcMinReal C.rate C.chain.transition t z y) ∧
      HasDerivWithinAt (fun s => ctmcMinReal C.rate C.chain.transition s x y)
        (∑' z, C.generator x z * ctmcMinReal C.rate C.chain.transition t z y) (Ici 0) t ∧
      Summable (fun z => ctmcMinReal C.rate C.chain.transition t x z * C.generator z y) ∧
      HasDerivWithinAt (fun s => ctmcMinReal C.rate C.chain.transition s x y)
        (∑' z, ctmcMinReal C.rate C.chain.transition t x z * C.generator z y) (Ici 0) t ∧
      (0 < t →
        HasDerivAt (fun s => ctmcMinReal C.rate C.chain.transition s x y)
          (∑' z, C.generator x z * ctmcMinReal C.rate C.chain.transition t z y) t ∧
        HasDerivAt (fun s => ctmcMinReal C.rate C.chain.transition s x y)
          (∑' z, ctmcMinReal C.rate C.chain.transition t x z * C.generator z y) t) := by
  have hK : ∀ x, ∑' y, C.chain.transition x y ≤ 1 := fun x => (C.chain.transition_row_sum x).le
  refine ⟨fun t x y hx => source_ctmc_unbounded_real_kernel C t x y hx, fun t ht x y => ?_⟩
  have hb := ctmc_backward_hasDerivWithinAt C.rate C.chain.transition C.rate_pos hK ht x y
  have hbs := (ctmc_backward_generator_sum C.rate C.chain.transition C.rate_pos hK ht x y).1
  obtain ⟨hfs, hf⟩ := ctmc_forward_hasDerivWithinAt C.rate C.chain.transition C.rate_pos hK ht x y
  exact ⟨hbs, hb, hfs, hf, fun htp => ⟨hb.hasDerivAt (Ici_mem_nhds htp),
    hf.hasDerivAt (Ici_mem_nhds htp)⟩⟩

/-- ch-poisson.tex 1909–1911: `P_0 = I` and
`Q(x,y) = ∂_{t=0^+} P_t(x,y) = lim_{t→0^+} (P_t(x,y) - P_0(x,y))/t`, no rate bound. -/
theorem source_ctmc_unbounded_generator_right_derivative (C : SourceCtmcOriginalConstruction Ω E)
    (x y : E) :
    ctmcMinReal C.rate C.chain.transition 0 x y = (if x = y then 1 else 0) ∧
    HasDerivWithinAt (fun s => ctmcMinReal C.rate C.chain.transition s x y) (C.generator x y)
      (Ici 0) 0 ∧
    Tendsto (fun t => (ctmcMinReal C.rate C.chain.transition t x y -
        ctmcMinReal C.rate C.chain.transition 0 x y) / t) (𝓝[>] 0) (𝓝 (C.generator x y)) := by
  have hK : ∀ x, ∑' y, C.chain.transition x y ≤ 1 := fun x => (C.chain.transition_row_sum x).le
  have hd := ctmc_right_derivative_zero C.rate C.chain.transition C.rate_pos hK x y
  refine ⟨ctmcMinReal_zero _ _ x y, hd, ?_⟩
  have := tendsto_slope_right_of_hasDerivWithinAt hd le_rfl
  simp only [zero_add] at this
  exact this

/-- ch-poisson.tex 1901–1903 (`solution positive minimale des EDO`), no rate bound: `P_t` is a
nonnegative solution with `P_0 = I` of each Kolmogorov system (see
`source_ctmc_unbounded_kolmogorov`), and it is the minimal one: every `R ≥ 0` on `ℝ_+` with
`R_0 = I` solving the backward (resp. forward) equation on `ℝ_+` (with summable series)
satisfies `P_t(x,y) ≤ R_t(x,y)`. -/
theorem source_ctmc_unbounded_kolmogorov_minimal (C : SourceCtmcOriginalConstruction Ω E) :
    (∀ t : ℝ, ∀ x y, 0 ≤ ctmcMinReal C.rate C.chain.transition t x y) ∧
    (∀ x y, ctmcMinReal C.rate C.chain.transition 0 x y = if x = y then 1 else 0) ∧
    ∀ (R : ℝ → E → E → ℝ), (∀ x y, R 0 x y = if x = y then 1 else 0) →
      (∀ t, 0 ≤ t → ∀ x y, 0 ≤ R t x y) →
      ((∀ t, 0 ≤ t → ∀ x y, Summable (fun z => C.generator x z * R t z y) ∧
          HasDerivWithinAt (fun s => R s x y) (∑' z, C.generator x z * R t z y) (Ici 0) t) →
        ∀ t, 0 ≤ t → ∀ x y, ctmcMinReal C.rate C.chain.transition t x y ≤ R t x y) ∧
      ((∀ t, 0 ≤ t → ∀ x y, Summable (fun z => R t x z * C.generator z y) ∧
          HasDerivWithinAt (fun s => R s x y) (∑' z, R t x z * C.generator z y) (Ici 0) t) →
        ∀ t, 0 ≤ t → ∀ x y, ctmcMinReal C.rate C.chain.transition t x y ≤ R t x y) := by
  have hK : ∀ x, ∑' y, C.chain.transition x y ≤ 1 := fun x => (C.chain.transition_row_sum x).le
  refine ⟨fun t x y => ENNReal.toReal_nonneg, ctmcMinReal_zero _ _, fun R hR0 hRnn => ⟨?_, ?_⟩⟩
  · exact ctmc_backward_minimal C.rate C.chain.transition C.rate_pos hK R hR0 hRnn
  · exact ctmc_forward_minimal C.rate C.chain.transition C.rate_pos hK R hR0 hRnn

end Endpoints

end ProSto.Poisson
