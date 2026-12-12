import ProSto.Gaussian.HeatBorelSpatialDifferentiation

/-! Ordinary first and genuine second derivatives of the bounded-Borel
convolution along actual coordinate lines. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Gaussian

theorem heatBorelConvolution_deriv_line {n : ℕ}
    (f : HeatBorelSpace n → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ y, |f y|≤M)
    (t : ℝ) (ht : 0<t) (x v : HeatBorelSpace n) (hv : ‖v‖≤1) (r : ℝ) :
    deriv (fun q : ℝ => heatBorelConvolution n f t (x+q•v)) r =
      ∫ y, f y*heatBorelSpatialDerivative t ((x-y)+r•v) v := by
  have houter : HasDerivAt (fun q : ℝ => heatBorelConvolution n f t ((x+r•v)+q•v))
      (∫ y, f y*heatBorelSpatialDerivative t ((x+r•v)-y) v) (r-r) := by
    simpa only [sub_self] using heatBorelConvolution_hasDerivAt_line_zero f hf M hb t ht (x+r•v) v hv
  have hh := houter.comp (h := fun q : ℝ => q-r) r ((hasDerivAt_id r).sub_const r)
  have hc : HasDerivAt (fun q : ℝ => heatBorelConvolution n f t (x+q•v))
      (∫ y, f y*heatBorelSpatialDerivative t ((x+r•v)-y) v) r := by
    convert hh using 1
    · funext q
      congr 1
      simp only [sub_smul]
      abel
    · simp only [mul_one]
  rw [hc.deriv]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [add_sub_right_comm x (r•v) y]

theorem heatBorelConvolution_second_hasDerivAt {n : ℕ}
    (f : HeatBorelSpace n → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ y, |f y|≤M)
    (t : ℝ) (ht : 0<t) (x v : HeatBorelSpace n) (hv : ‖v‖≤1) :
    HasDerivAt (deriv (fun q : ℝ => heatBorelConvolution n f t (x+q•v)))
      (∫ y, f y*heatBorelSpatialSecond t (x-y) v) 0 := by
  have he : deriv (fun q : ℝ => heatBorelConvolution n f t (x+q•v)) =
      (fun r : ℝ => ∫ y, f y*heatBorelSpatialDerivative t ((x-y)+r•v) v) :=
    funext (heatBorelConvolution_deriv_line f hf M hb t ht x v hv)
  rw [he]
  exact heatBorelSpatialDerivativeIntegral_hasDerivAt_line_zero f hf M hb t ht x v hv

theorem heatBorelConvolution_second_deriv {n : ℕ}
    (f : HeatBorelSpace n → ℝ) (hf : Measurable f) (M : ℝ) (hb : ∀ y, |f y|≤M)
    (t : ℝ) (ht : 0<t) (x v : HeatBorelSpace n) (hv : ‖v‖≤1) :
    deriv (deriv (fun q : ℝ => heatBorelConvolution n f t (x+q•v))) 0 =
      ∫ y, f y*heatBorelSpatialSecond t (x-y) v :=
  (heatBorelConvolution_second_hasDerivAt f hf M hb t ht x v hv).deriv
end ProSto.Gaussian
