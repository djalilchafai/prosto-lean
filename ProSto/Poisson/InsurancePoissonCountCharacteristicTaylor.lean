import ProSto.Poisson.InsurancePoissonCountCharacteristicCalculation

/-! The literal second-order exponential expansion in exam2025:401–402.
The remainder is the actual exponential minus its quadratic Taylor polynomial,
and its scaled error tends to zero along the full nonnegative real time axis.
-/

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology NNReal

noncomputable section
namespace ProSto.Poisson

def insurancePoissonCountCFSmallArgument (θ : ℝ) (t : ℝ≥0) : ℂ :=
  ((θ/Real.sqrt (t : ℝ) : ℝ) : ℂ)*Complex.I

def insurancePoissonCountCFExpRemainder (θ : ℝ) (t : ℝ≥0) : ℂ :=
  Complex.exp (insurancePoissonCountCFSmallArgument θ t) -
    (1 + insurancePoissonCountCFSmallArgument θ t +
      insurancePoissonCountCFSmallArgument θ t ^ 2 / 2)

def insurancePoissonCountCFScaledRemainder (rate θ : ℝ) (t : ℝ≥0) : ℂ :=
  ((rate*(t : ℝ) : ℝ) : ℂ)*insurancePoissonCountCFExpRemainder θ t

theorem insurancePoissonCountCFSmallArgument_tendsto (θ : ℝ) :
    Tendsto (insurancePoissonCountCFSmallArgument θ) atTop (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hs := Real.tendsto_sqrt_atTop.comp ht
  have hr : Tendsto (fun t : ℝ≥0 ↦ θ/Real.sqrt (t : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop hs
  change Tendsto (fun t : ℝ≥0 ↦ ((θ / Real.sqrt (t : ℝ) : ℝ) : ℂ)*Complex.I) atTop (𝓝 0)
  simpa only [Complex.ofReal_zero, zero_mul, Function.comp_def] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul_const Complex.I

theorem insurancePoissonCountCFExpRemainder_littleO (θ : ℝ) :
    insurancePoissonCountCFExpRemainder θ =o[atTop]
      (fun t : ℝ≥0 ↦ insurancePoissonCountCFSmallArgument θ t ^ 2) := by
  have hh := (Complex.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto
    (insurancePoissonCountCFSmallArgument_tendsto θ)
  convert hh using 1
  · funext t
    simp [insurancePoissonCountCFExpRemainder, Finset.sum_range_succ]
  · rfl

theorem insurancePoissonCountCFScaledRemainder_tendsto (rate θ : ℝ) :
    Tendsto (insurancePoissonCountCFScaledRemainder rate θ) atTop (𝓝 0) := by
  by_cases hθ : θ=0
  · subst θ
    convert (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 ↦ (0 : ℂ)) atTop (𝓝 0)) using 1
    funext t
    simp [insurancePoissonCountCFScaledRemainder, insurancePoissonCountCFExpRemainder,
      insurancePoissonCountCFSmallArgument]
  let z := insurancePoissonCountCFSmallArgument θ
  let R := insurancePoissonCountCFExpRemainder θ
  have hratio : Tendsto (fun t : ℝ≥0 ↦ R t / z t ^ 2) atTop (𝓝 (0 : ℂ)) := by
    have hh := (insurancePoissonCountCFExpRemainder_littleO θ).tendsto_inv_smul_nhds_zero
    convert hh using 1
    funext t
    simp [z, R, div_eq_mul_inv, mul_comm]
  have hz : ∀ᶠ t : ℝ≥0 in atTop, z t ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    dsimp [z, insurancePoissonCountCFSmallArgument]
    apply mul_ne_zero _ Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero hθ
      (Real.sqrt_pos.mpr (show (0 : ℝ)<t from ht)).ne')
  have hscale : Tendsto (fun t : ℝ≥0 ↦ (t : ℂ)*z t ^ 2) atTop (𝓝 (-(θ : ℂ)^2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    dsimp [z, insurancePoissonCountCFSmallArgument]
    have hs : (Real.sqrt (t : ℝ) : ℂ)^2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt t.prop
    rw [div_eq_mul_inv, mul_pow, ← mul_assoc, Complex.I_sq]
    push_cast
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ)<t from ht))]
    rw [hs]
  have hp := (hscale.const_mul (rate : ℂ)).mul hratio
  simp only [mul_zero] at hp
  apply hp.congr'
  filter_upwards [hz] with t ht
  rw [mul_assoc, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 ht)]
  simp [insurancePoissonCountCFScaledRemainder, R, Complex.ofReal_mul, mul_assoc]

theorem insurancePoissonCountCFExponent_taylor_identity (rate θ : ℝ)
    (t : ℝ≥0) (ht : 0 < t) :
    insurancePoissonCountCFExponent rate θ t =
      -((rate*θ^2 : ℝ) : ℂ)/2 + insurancePoissonCountCFScaledRemainder rate θ t := by
  unfold insurancePoissonCountCFExponent insurancePoissonCountCFScaledRemainder
    insurancePoissonCountCFExpRemainder insurancePoissonCountCFSmallArgument
  have hs : (Real.sqrt (t : ℝ) : ℂ)^2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt t.prop
  have hn : (Real.sqrt (t : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (show (0 : ℝ)<t from ht)).ne'
  push_cast
  field_simp
  simp only [Complex.I_sq]
  rw [← hs]
  ring

theorem insurancePoissonCountCFScaledRemainder_littleO_one (rate θ : ℝ) :
    insurancePoissonCountCFScaledRemainder rate θ =o[atTop] (fun _ : ℝ≥0 ↦ (1 : ℂ)) :=
  (Asymptotics.isLittleO_one_iff ℂ).mpr (insurancePoissonCountCFScaledRemainder_tendsto rate θ)

theorem insurancePoissonCountCFExponent_tendsto (rate θ : ℝ) :
    Tendsto (insurancePoissonCountCFExponent rate θ) atTop (𝓝 (-((rate*θ^2 : ℝ) : ℂ)/2)) := by
  have hh := (tendsto_const_nhds (x := -((rate*θ^2 : ℝ) : ℂ)/2)).add
    (insurancePoissonCountCFScaledRemainder_tendsto rate θ)
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  exact (insurancePoissonCountCFExponent_taylor_identity rate θ t ht).symm

end ProSto.Poisson
