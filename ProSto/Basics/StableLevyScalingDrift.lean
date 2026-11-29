import ProSto.Basics.StableLevyMeasureHomogeneity
import ProSto.Basics.StableLevyContinuousCharacteristicKernel

/-! Actual finite scaling drift for continuous compensation. Its
integrability follows from the derived Lévy measure homogeneity and
integrable Fourier kernels, including the alpha-one asymmetric case. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableLevyScalingDriftIntegrand (c x : ℝ) : ℝ :=
  c*stableLevyContinuousTruncation x-stableLevyContinuousTruncation (c*x)

def stableLevyScalingDrift (α p c : ℝ) : ℝ :=
  ∫ x, stableLevyScalingDriftIntegrand c x ∂stableLevyJumpMeasure α p

theorem stableLevy_kernel_scaled_integrable (α p c t : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c) :
    Integrable (fun x => stableLevyContinuousCharacteristicKernel t (c*x))
      (stableLevyJumpMeasure α p) := by
  have hi : Integrable (stableLevyContinuousCharacteristicKernel t)
      ((stableLevyJumpMeasure α p).map (fun x => c*x)) := by
    rw [stableLevyJumpMeasure_homogeneity α p c hc]
    exact (stableLevyContinuousCharacteristicKernel_integrable α p t hα hα2 hp0 hp1).smul_measure
      ENNReal.ofReal_ne_top
  exact hi.comp_measurable (by fun_prop)

theorem stableLevyScalingDriftIntegrand_integrable (α p c : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c) :
    Integrable (stableLevyScalingDriftIntegrand c) (stableLevyJumpMeasure α p) := by
  have hi := ((stableLevy_kernel_scaled_integrable α p c 1 hα hα2 hp0 hp1 hc).sub
    (stableLevyContinuousCharacteristicKernel_integrable α p c hα hα2 hp0 hp1)).im
  change Integrable (fun x => (stableLevyContinuousCharacteristicKernel 1 (c*x)-
    stableLevyContinuousCharacteristicKernel c x).im) (stableLevyJumpMeasure α p) at hi
  have he : (fun x => (stableLevyContinuousCharacteristicKernel 1 (c*x)-
      stableLevyContinuousCharacteristicKernel c x).im) = stableLevyScalingDriftIntegrand c := by
    funext x
    simp only [stableLevyContinuousCharacteristicKernel,stableLevyScalingDriftIntegrand,one_mul,
      Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add,zero_sub,Complex.one_im]
    ring
  rw [he] at hi
  exact hi

theorem stableLevy_kernel_scale_identity (c t x : ℝ) :
    stableLevyContinuousCharacteristicKernel t (c*x) =
      stableLevyContinuousCharacteristicKernel (c*t) x+
        ((t : ℂ)*Complex.I)*(stableLevyScalingDriftIntegrand c x : ℂ) := by
  have he : ((t*(c*x) : ℝ) : ℂ)*Complex.I = (((c*t)*x : ℝ) : ℂ)*Complex.I := by
    push_cast
    ring
  unfold stableLevyContinuousCharacteristicKernel stableLevyScalingDriftIntegrand
  rw [he]
  push_cast
  ring

theorem stableLevy_exponent_scaling (α p c t : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c) :
    ((c^α : ℝ) : ℂ)*stableLevyContinuousCharacteristicExponent α p t =
      stableLevyContinuousCharacteristicExponent α p (c*t)+
        ((t : ℂ)*Complex.I)*(stableLevyScalingDrift α p c : ℂ) := by
  have hleft : (∫ x, stableLevyContinuousCharacteristicKernel t (c*x) ∂stableLevyJumpMeasure α p) =
      ((c^α : ℝ) : ℂ)*stableLevyContinuousCharacteristicExponent α p t := by
    rw [← integral_map (by fun_prop : Measurable (fun x : ℝ => c*x)).aemeasurable
      (stableLevyContinuousCharacteristicKernel_continuous t).aestronglyMeasurable,
      stableLevyJumpMeasure_homogeneity α p c hc,integral_smul_measure,
      ENNReal.toReal_ofReal (rpow_pos_of_pos hc α).le,Complex.real_smul]
    rfl
  rw [← hleft]
  have he := funext (stableLevy_kernel_scale_identity c t)
  rw [he,integral_add (f := stableLevyContinuousCharacteristicKernel (c*t))
    (g := fun x => ((t : ℂ)*Complex.I)*(stableLevyScalingDriftIntegrand c x : ℂ))
    (stableLevyContinuousCharacteristicKernel_integrable α p (c*t) hα hα2 hp0 hp1)
    ((stableLevyScalingDriftIntegrand_integrable α p c hα hα2 hp0 hp1 hc).ofReal.const_mul _),
    integral_const_mul,integral_complex_ofReal]
  rfl

end ProSto.Basics
