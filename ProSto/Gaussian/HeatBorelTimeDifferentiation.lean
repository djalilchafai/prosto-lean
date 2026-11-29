import ProSto.Gaussian.HeatBorelTimeLocalBounds

/-! Genuine positive-time derivative of convolution for bounded Borel input,
proved by differentiation under the actual Lebesgue integral. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Gaussian

theorem heatBorelConvolution_hasDerivAt_time {n : ℕ}
    (f : HeatBorelSpace n → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ y, |f y|≤M)
    (t : ℝ) (ht : 0<t) (x : HeatBorelSpace n) :
    Integrable (fun y => f y*heatBorelTimeDerivative t (x-y)) ∧
    HasDerivAt (fun s : ℝ => heatBorelConvolution n f s x)
      (∫ y, f y*heatBorelTimeDerivative t (x-y)) t := by
  obtain ⟨C,hC0,hC⟩ := heatBorelTimeDerivative_local_bound n t ht
  have hM : 0≤M := (abs_nonneg (f 0)).trans (hb 0)
  have he := ((heatBorelGaussianEnvelope_integrable n (1/(4*t)) (by positivity)).comp_sub_left x).const_mul (M*C)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Icc (t/2) (2*t)) (bound := fun y => (M*C)*heatBorelGaussianEnvelope (1/(4*t)) (x-y))
    (F' := fun s y => f y*heatBorelTimeDerivative s (x-y))
    (Icc_mem_nhds (by linarith) (by linarith))
  · exact Filter.Eventually.of_forall (fun s =>
      (hf.mul ((heatBorelKernel_measurable n s).comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
  · exact heatBorelConvolution_integrable f hf M hb t ht x
  · exact (hf.mul ((heatBorelTimeDerivative_measurable t).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · filter_upwards with y
    intro s hs
    rw [Real.norm_eq_abs,abs_mul]
    calc
      _ ≤ M*(C*heatBorelGaussianEnvelope (1/(4*t)) (x-y)) :=
        mul_le_mul (hb y) (hC s hs (x-y)) (abs_nonneg _) hM
      _ = _ := by ring
  · exact he
  · filter_upwards with y
    intro s hs
    have hspos : 0<s := lt_of_lt_of_le (by linarith : 0<t/2) hs.1
    exact (heatBorelKernel_hasDerivAt_time n s hspos (x-y)).const_mul (f y)
end ProSto.Gaussian
