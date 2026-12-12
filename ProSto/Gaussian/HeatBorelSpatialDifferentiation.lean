import ProSto.Gaussian.HeatBorelConvolutionCore

/-! Differentiation of the actual bounded-Borel convolution under its
Lebesgue integral, with the local Gaussian bounds derived in the preceding
modules. Input derivatives are never required. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Gaussian

theorem heatBorelIntegral_hasDerivAt_line_zero {n : ℕ}
    (f : HeatBorelSpace n → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ y, |f y|≤M)
    (k k' : HeatBorelSpace n → ℝ) (hk : Measurable k) (hk' : Measurable k')
    (x v : HeatBorelSpace n) (hi : Integrable (fun y => f y*k (x-y)))
    (hd : ∀ z r, HasDerivAt (fun q : ℝ => k (z+q•v)) (k' (z+r•v)) r)
    (a C : ℝ) (ha : 0<a)
    (hbd : ∀ z (r : ℝ), |r|≤1 → |k' (z+r•v)| ≤ C*heatBorelGaussianEnvelope a z) :
    HasDerivAt (fun r : ℝ => ∫ y, f y*k ((x-y)+r•v)) (∫ y, f y*k' (x-y)) 0 := by
  have hM : 0≤M := (abs_nonneg (f 0)).trans (hb 0)
  have he := ((heatBorelGaussianEnvelope_integrable n a ha).comp_sub_left x).const_mul (M*C)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r y => f y*k ((x-y)+r•v)) (F' := fun r y => f y*k' ((x-y)+r•v))
    (μ := volume) (bound := fun y => (M*C)*heatBorelGaussianEnvelope a (x-y))
    (s := Icc (-1:ℝ) 1) (x₀ := (0:ℝ))
    (Icc_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall (fun r =>
      (hf.mul (hk.comp ((measurable_const.sub measurable_id).add measurable_const))).aestronglyMeasurable))
    (by simpa only [zero_smul,add_zero] using hi)
    (by
      simp only [zero_smul,add_zero]
      exact (hf.mul (hk'.comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun y => by
      intro r hr
      rw [Real.norm_eq_abs,abs_mul]
      have hrr : |r|≤1 := abs_le.mpr hr
      calc
        _ ≤ M*(C*heatBorelGaussianEnvelope a (x-y)) :=
          mul_le_mul (hb y) (hbd (x-y) r hrr) (abs_nonneg _) hM
        _ = _ := by ring)) he
    (Filter.Eventually.of_forall (fun y r _ => (hd (x-y) r).const_mul (f y)))
  simpa only [zero_smul,add_zero] using h.2

theorem heatBorelConvolution_hasDerivAt_line_zero {n : ℕ}
    (f : HeatBorelSpace n → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ y, |f y|≤M)
    (t : ℝ) (ht : 0<t) (x v : HeatBorelSpace n) (hv : ‖v‖≤1) :
    HasDerivAt (fun r : ℝ => heatBorelConvolution n f t (x+r•v))
      (∫ y, f y*heatBorelSpatialDerivative t (x-y) v) 0 := by
  have h := heatBorelIntegral_hasDerivAt_line_zero f hf M hb (sourceHeatKernel n t)
    (fun z => heatBorelSpatialDerivative t z v) (heatBorelKernel_measurable n t)
    (heatBorelSpatialDerivative_measurable t v) x v (heatBorelConvolution_integrable f hf M hb t ht x)
    (fun z r => heatBorelKernel_hasDerivAt_line t ht z v r) (1/(4*t))
    (heatBorelSpatialBound n t*(2/t)) (by positivity)
    (fun z r hr => heatBorelSpatialDerivative_local_bound t ht z v r hv hr)
  have hfun : (fun r : ℝ => heatBorelConvolution n f t (x+r•v)) =
      fun r : ℝ => ∫ y, f y*sourceHeatKernel n t ((x-y)+r•v) := by
    funext r
    unfold heatBorelConvolution
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change f y * sourceHeatKernel n t (x + r•v - y) = f y * sourceHeatKernel n t ((x-y)+r•v)
    rw [sub_add_eq_add_sub]
  rw [hfun]
  exact h

theorem heatBorelSpatialDerivativeIntegral_hasDerivAt_line_zero {n : ℕ}
    (f : HeatBorelSpace n → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ y, |f y|≤M)
    (t : ℝ) (ht : 0<t) (x v : HeatBorelSpace n) (hv : ‖v‖≤1) :
    HasDerivAt (fun r : ℝ => ∫ y, f y*heatBorelSpatialDerivative t ((x-y)+r•v) v)
      (∫ y, f y*heatBorelSpatialSecond t (x-y) v) 0 :=
  heatBorelIntegral_hasDerivAt_line_zero f hf M hb (fun z => heatBorelSpatialDerivative t z v)
    (fun z => heatBorelSpatialSecond t z v) (heatBorelSpatialDerivative_measurable t v)
    (heatBorelSpatialSecond_measurable t v) x v (heatBorelSpatialDerivative_integrable f hf M hb t ht x v hv)
    (fun z r => heatBorelSpatialDerivative_hasDerivAt_line t ht z v r) (1/(4*t))
    (heatBorelSpatialBound n t*(2/t^2+1/t)) (by positivity)
    (fun z r hr => heatBorelSpatialSecond_local_bound t ht z v r hv hr)
end ProSto.Gaussian
