import ProSto.Gaussian.HeatBorelSpatialLocalBounds
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Actual heat convolution with an arbitrary bounded Borel real input. No
continuity of the input, compact support or finite input integral is assumed. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Gaussian

def heatBorelConvolution (n : ℕ) (f : HeatBorelSpace n → ℝ) (t : ℝ) (x : HeatBorelSpace n) : ℝ :=
  ∫ y, f y * sourceHeatKernel n t (x-y)

def heatBorelConvolutionLaplacian (n : ℕ) (f : HeatBorelSpace n → ℝ) (t : ℝ) (x : HeatBorelSpace n) : ℝ :=
  ∑ i : Fin n, deriv (deriv (fun r : ℝ => heatBorelConvolution n f t
    (x+r•(EuclideanSpace.basisFun (Fin n) ℝ) i))) 0

theorem heatBorelWeighted_integrable {n : ℕ} (f : HeatBorelSpace n → ℝ) (hf : Measurable f)
    (M : ℝ) (hb : ∀ y, |f y| ≤ M) (k : HeatBorelSpace n → ℝ) (hk : Measurable k)
    (a C : ℝ) (ha : 0<a) (hC : 0≤C) (hbd : ∀ z, |k z| ≤ C*heatBorelGaussianEnvelope a z)
    (x : HeatBorelSpace n) : Integrable (fun y => f y*k (x-y)) := by
  have hM : 0≤M := (abs_nonneg (f 0)).trans (hb 0)
  have he := (heatBorelGaussianEnvelope_integrable n a ha).comp_sub_left x
  apply (he.const_mul (M*C)).mono'
  · exact (hf.mul (hk.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul]
    calc
      _ ≤ M*(C*heatBorelGaussianEnvelope a (x-y)) :=
        mul_le_mul (hb y) (hbd (x-y)) (abs_nonneg _) hM
      _ = _ := by ring

theorem heatBorelKernel_measurable (n : ℕ) (t : ℝ) : Measurable (sourceHeatKernel n t) := by
  unfold sourceHeatKernel
  fun_prop

theorem heatBorelSpatialDerivative_measurable {n : ℕ} (t : ℝ) (v : HeatBorelSpace n) :
    Measurable (fun z => heatBorelSpatialDerivative t z v) := by
  unfold heatBorelSpatialDerivative sourceHeatKernel
  fun_prop

theorem heatBorelSpatialSecond_measurable {n : ℕ} (t : ℝ) (v : HeatBorelSpace n) :
    Measurable (fun z => heatBorelSpatialSecond t z v) := by
  unfold heatBorelSpatialSecond sourceHeatKernel
  fun_prop

theorem heatBorelTimeDerivative_measurable {n : ℕ} (t : ℝ) :
    Measurable (heatBorelTimeDerivative (n := n) t) := by
  unfold heatBorelTimeDerivative sourceHeatKernel
  fun_prop

theorem heatBorelConvolution_integrable {n : ℕ} (f : HeatBorelSpace n → ℝ) (hf : Measurable f)
    (M : ℝ) (hb : ∀ y, |f y| ≤ M) (t : ℝ) (ht : 0<t) (x : HeatBorelSpace n) :
    Integrable (fun y => f y*sourceHeatKernel n t (x-y)) := by
  apply heatBorelWeighted_integrable f hf M hb _ (heatBorelKernel_measurable n t)
    (1/(4*t)) (heatBorelSpatialBound n t) (by positivity) (heatBorelSpatialBound_nonnegative n t ht) _ x
  intro z
  simpa only [zero_smul,add_zero] using heatBorelKernel_local_spatial_bound t ht z 0 0 (by simp) (by simp)

theorem heatBorelSpatialDerivative_integrable {n : ℕ} (f : HeatBorelSpace n → ℝ) (hf : Measurable f)
    (M : ℝ) (hb : ∀ y, |f y| ≤ M) (t : ℝ) (ht : 0<t) (x v : HeatBorelSpace n) (hv : ‖v‖≤1) :
    Integrable (fun y => f y*heatBorelSpatialDerivative t (x-y) v) := by
  apply heatBorelWeighted_integrable f hf M hb _ (heatBorelSpatialDerivative_measurable t v)
    (1/(4*t)) (heatBorelSpatialBound n t*(2/t)) (by positivity)
    (mul_nonneg (heatBorelSpatialBound_nonnegative n t ht) (by positivity)) _ x
  intro z
  simpa only [zero_smul,add_zero] using heatBorelSpatialDerivative_local_bound t ht z v 0 hv (by simp)

theorem heatBorelSpatialSecond_integrable {n : ℕ} (f : HeatBorelSpace n → ℝ) (hf : Measurable f)
    (M : ℝ) (hb : ∀ y, |f y| ≤ M) (t : ℝ) (ht : 0<t) (x v : HeatBorelSpace n) (hv : ‖v‖≤1) :
    Integrable (fun y => f y*heatBorelSpatialSecond t (x-y) v) := by
  apply heatBorelWeighted_integrable f hf M hb _ (heatBorelSpatialSecond_measurable t v)
    (1/(4*t)) (heatBorelSpatialBound n t*(2/t^2+1/t)) (by positivity)
    (mul_nonneg (heatBorelSpatialBound_nonnegative n t ht) (by positivity)) _ x
  intro z
  simpa only [zero_smul,add_zero] using heatBorelSpatialSecond_local_bound t ht z v 0 hv (by simp)
end ProSto.Gaussian
