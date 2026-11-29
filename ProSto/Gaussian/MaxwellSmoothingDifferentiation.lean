import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Differentiating the Gaussian smoothing kernel

Source: `ch-gaussiennes.tex:435–440`. This module records the first
differentiation-under-the-integral step for the explicit Gaussian kernel. The
parameter-integral theorem is applied with an integrable bound on its first
derivative; higher derivatives are a separate remaining step toward the
source's `C∞` assertion.
-/

open MeasureTheory
open Filter
open scoped Topology

namespace ProSto.Gaussian

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The centered isotropic Gaussian kernel, omitting its positive normalizing
constant (which does not affect differentiability). -/
def maxwellGaussianKernel (x : E) : ℝ := Real.exp (-(‖x‖ ^ 2) / 2)

/-- The derivative of the translated kernel with respect to its first
argument. -/
def maxwellGaussianKernelFDeriv (x : E) : E →L[ℝ] ℝ :=
  (-maxwellGaussianKernel x) • innerSL ℝ x

theorem hasFDerivAt_maxwellGaussianKernel (x : E) :
    HasFDerivAt maxwellGaussianKernel (maxwellGaussianKernelFDeriv x) x := by
  have hnorm : HasFDerivAt (fun z : E => ‖z‖ ^ 2)
      (2 • innerSL ℝ x) x := hasStrictFDerivAt_norm_sq x |>.hasFDerivAt
  have hexpArg : HasFDerivAt (fun z : E => -(‖z‖ ^ 2) / 2)
      ((-1 / 2 : ℝ) • (2 • innerSL ℝ x)) x := by
    convert hnorm.const_mul (-1 / 2 : ℝ) using 1
    · funext z
      ring
  have hexp := hexpArg.exp
  convert hexp using 1
  · funext z
    simp [maxwellGaussianKernel]
  · ext v
    simp [maxwellGaussianKernelFDeriv, smul_smul]
    rw [maxwellGaussianKernel]
    ring_nf

/-- Derivative formula for the translated kernel `z ↦ g (z-y)`. -/
theorem hasFDerivAt_maxwellGaussianKernel_sub (x y : E) :
    HasFDerivAt (fun z : E => maxwellGaussianKernel (z - y))
      (maxwellGaussianKernelFDeriv (x - y)) x := by
  convert (hasFDerivAt_maxwellGaussianKernel (x - y)).comp x
    (hasFDerivAt_id x |>.sub_const y) using 1 <;> simp [Function.comp_def]

/-- The first derivative of the standard Gaussian kernel is globally bounded
by `2`. -/
theorem maxwellGaussianKernelFDeriv_norm_le_two (x : E) :
    ‖maxwellGaussianKernelFDeriv x‖ ≤ 2 := by
  rw [maxwellGaussianKernelFDeriv, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs]
  simp only [maxwellGaussianKernel, abs_neg, abs_of_pos (Real.exp_pos _)]
  set r : ℝ := ‖x‖
  have hr : 0 ≤ r := norm_nonneg _
  by_cases hsmall : r ≤ 1
  · calc
      Real.exp (-r ^ 2 / 2) * r ≤ 1 * r :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])) hr
      _ ≤ 2 := by nlinarith
  · have hlarge : 1 < r := lt_of_not_ge hsmall
    have hr2 : r ≤ r ^ 2 := by nlinarith
    let u : ℝ := r ^ 2 / 2
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have harg : -r ^ 2 / 2 = -u := by dsimp [u]; ring
    calc
      Real.exp (-r ^ 2 / 2) * r ≤ Real.exp (-u) * r ^ 2 := by
        rw [harg]
        exact mul_le_mul_of_nonneg_left hr2 (Real.exp_pos _).le
      _ = 2 * (u * Real.exp (-u)) := by
        dsimp [u]
        ring
      _ ≤ 2 * Real.exp (-1) := by
        gcongr
        exact Real.mul_exp_neg_le_exp_neg_one u
      _ ≤ 2 := by
        have he : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        nlinarith [Real.exp_pos (-1)]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Differentiation under a finite measure for the Gaussian kernel, provided
the displayed pointwise derivative has an integrable uniform-in-space bound.
The Gaussian-specific bound is to be supplied separately, rather than
hidden in the parameter-integral argument. -/
theorem hasFDerivAt_gaussianKernel_integral
    {μ : Measure E} [IsFiniteMeasure μ]
    (bound : E → ℝ) (hbound_nonneg : ∀ y, 0 ≤ bound y)
    (hbound_int : Integrable bound μ)
    (hderiv_bound : ∀ x y,
      ‖maxwellGaussianKernelFDeriv (x - y)‖ ≤ bound y)
    (x : E) :
    HasFDerivAt (fun z => ∫ y, maxwellGaussianKernel (z - y) ∂μ)
      (∫ y, maxwellGaussianKernelFDeriv (x - y) ∂μ) x := by
  classical
  let integrand : E → E → ℝ := fun z y => maxwellGaussianKernel (z - y)
  let integrandDeriv : E → (E →L[ℝ] ℝ) := fun y =>
    maxwellGaussianKernelFDeriv (x - y)
  have hF_meas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (integrand z) μ := by
    filter_upwards [] with z
    change AEStronglyMeasurable (fun y => maxwellGaussianKernel (z - y)) μ
    exact (by fun_prop [maxwellGaussianKernel] :
      Continuous (fun y => maxwellGaussianKernel (z - y))).aestronglyMeasurable
  have hF_int : Integrable (integrand x) μ := by
    change Integrable (fun y => maxwellGaussianKernel (x - y)) μ
    apply (integrable_const (1 : ℝ) : Integrable (fun _ : E => (1 : ℝ)) μ).mono'
    · exact (by fun_prop [maxwellGaussianKernel] :
        Continuous (fun y => maxwellGaussianKernel (x - y))).aestronglyMeasurable
    · filter_upwards [] with y
      change |Real.exp (-(‖x - y‖ ^ 2) / 2)| ≤ 1
      rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_one_iff.mpr
      nlinarith [sq_nonneg ‖x - y‖]
  have hF'_meas : AEStronglyMeasurable integrandDeriv μ := by
    change AEStronglyMeasurable (fun y => maxwellGaussianKernelFDeriv (x - y)) μ
    exact (by fun_prop [maxwellGaussianKernelFDeriv, maxwellGaussianKernel] :
      Continuous (fun y => maxwellGaussianKernelFDeriv (x - y))).aestronglyMeasurable
  have h_lip : ∀ᵐ y ∂μ,
      LipschitzOnWith (Real.nnabs (bound y)) (integrand · y) Set.univ := by
    filter_upwards [] with y
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z _ => (hasFDerivAt_maxwellGaussianKernel_sub z y).differentiableAt)
      (fun z _ => ?_) convex_univ
    have hz := hasFDerivAt_maxwellGaussianKernel_sub z y
    rw [hz.fderiv]
    rw [Real.nnabs_of_nonneg (hbound_nonneg y)]
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (hbound_nonneg y)]
    exact hderiv_bound z y
  have h_diff : ∀ᵐ y ∂μ,
      HasFDerivAt (integrand · y) (integrandDeriv y) x := by
    filter_upwards [] with y
    exact hasFDerivAt_maxwellGaussianKernel_sub x y
  exact (hasFDerivAt_integral_of_dominated_loc_of_lip
    (s := Set.univ) (bound := bound) (x₀ := x) (F := integrand) (F' := integrandDeriv)
    (μ := μ) (𝕜 := ℝ) (E := ℝ) (H := E)
    (univ_mem : Set.univ ∈ 𝓝 x) hF_meas hF_int hF'_meas h_lip hbound_int h_diff).2

/-- Specialization of differentiation under the integral to the standard
Gaussian kernel. Its first derivative is globally bounded by `2`, so every
finite input measure supplies the required integrable majorant. -/
theorem hasFDerivAt_gaussianKernel_integral_finite
    {μ : Measure E} [IsFiniteMeasure μ] (x : E) :
    HasFDerivAt (fun z => ∫ y, maxwellGaussianKernel (z - y) ∂μ)
      (∫ y, maxwellGaussianKernelFDeriv (x - y) ∂μ) x := by
  apply hasFDerivAt_gaussianKernel_integral (μ := μ) (bound := fun _ => 2)
    (hbound_nonneg := fun _ => by norm_num)
    (hbound_int := integrable_const (2 : ℝ))
    (hderiv_bound := fun z y => by
      simpa using maxwellGaussianKernelFDeriv_norm_le_two (z - y))

/-- The Gaussian smoothing kernel is continuously differentiable for a finite
input measure. This is the first-order instance of the source's smoothness
claim; this module does not assert higher-order differentiability. -/
theorem maxwellGaussianSmoothing_contDiff_one
    {μ : Measure E} [IsFiniteMeasure μ] :
    ContDiff ℝ 1 (fun x => ∫ y, maxwellGaussianKernel (x - y) ∂μ) := by
  let deriv : E → E → (E →L[ℝ] ℝ) := fun x y =>
    maxwellGaussianKernelFDeriv (x - y)
  let bound : E → ℝ := fun _ => 2
  have hmeas : ∀ x, AEStronglyMeasurable (deriv x) μ := by
    intro x
    change AEStronglyMeasurable
      (fun y => maxwellGaussianKernelFDeriv (x - y)) μ
    exact (by fun_prop [maxwellGaussianKernelFDeriv,
      maxwellGaussianKernel] : Continuous
        (fun y => maxwellGaussianKernelFDeriv (x - y))).aestronglyMeasurable
  have hbound : ∀ x, ∀ᵐ y ∂μ, ‖deriv x y‖ ≤ bound y := by
    intro x
    filter_upwards [] with y
    exact_mod_cast maxwellGaussianKernelFDeriv_norm_le_two (x - y)
  have hbound_int : Integrable bound μ := by
    exact integrable_const (2 : ℝ)
  have hcont : ∀ᵐ y ∂μ, Continuous (fun x => deriv x y) := by
    filter_upwards [] with y
    change Continuous (fun x => maxwellGaussianKernelFDeriv (x - y))
    fun_prop [maxwellGaussianKernelFDeriv, maxwellGaussianKernel]
  have hderiv_cont : Continuous (fun x => ∫ y, deriv x y ∂μ) :=
    continuous_of_dominated hmeas hbound hbound_int hcont
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨fun x => ∫ y, deriv x y ∂μ,
    hderiv_cont, ?_⟩
  intro x
  simpa [deriv] using hasFDerivAt_gaussianKernel_integral_finite (μ := μ) x

end

end ProSto.Gaussian
