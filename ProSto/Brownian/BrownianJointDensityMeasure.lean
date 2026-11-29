import ProSto.Brownian.BrownianJointDensityKernel

/-! Nonnegative Fubini identifies the candidate's endpoint marginal and mixed
reflection tails, and derives normalization. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

lemma brownianJointDensityMeasure_rectangle (t : ℝ≥0)
    (A D : Set ℝ) (hA : MeasurableSet A) (hD : MeasurableSet D) :
    brownianSupremumEndpointDensityMeasure t (A ×ˢ D) =
      ∫⁻ y in D, ∫⁻ x in A, brownianSupremumEndpointDensity t (x,y) := by
  rw [brownianSupremumEndpointDensityMeasure, withDensity_apply _ (hA.prod hD)]
  change (∫⁻ p, brownianSupremumEndpointDensity t p ∂
    (((volume : Measure ℝ).prod volume).restrict (A ×ˢ D))) = _
  rw [← Measure.prod_restrict A D]
  exact lintegral_prod_symm _ (measurable_brownianSupremumEndpointDensity t).aemeasurable

/-- The candidate's endpoint marginal is the actual centered Gaussian. -/
theorem brownianJointDensityMeasure_marginal (t : ℝ≥0) (ht : 0 < t)
    (D : Set ℝ) (hD : MeasurableSet D) :
    brownianSupremumEndpointDensityMeasure t (univ ×ˢ D) = (gaussianReal 0 t) D := by
  rw [brownianJointDensityMeasure_rectangle t univ D MeasurableSet.univ hD,
    Measure.restrict_univ]
  simp_rw [brownianJointDensity_inner_all t ht]
  rw [gaussianReal_of_var_ne_zero 0 ht.ne', withDensity_apply _ hD]

/-- Total mass one is derived, rather than assumed to make the density usable. -/
theorem brownianJointDensityMeasure_isProbability (t : ℝ≥0) (ht : 0 < t) :
    IsProbabilityMeasure (brownianSupremumEndpointDensityMeasure t) := by
  constructor
  have hh := brownianJointDensityMeasure_marginal t ht univ MeasurableSet.univ
  simpa only [univ_prod_univ, measure_univ] using hh

/-- Precisely the mixed tail appearing in source bmreflec(ii). -/
theorem brownianJointDensityMeasure_reflection (t : ℝ≥0) (ht : 0 < t)
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ a) :
    brownianSupremumEndpointDensityMeasure t (Ici a ×ˢ Iic b) =
      (gaussianReal 0 t) (Ici (2*a-b)) := by
  rw [brownianJointDensityMeasure_rectangle t (Ici a) (Iic b) measurableSet_Ici measurableSet_Iic]
  have he : (∫⁻ y in Iic b, ∫⁻ x in Ici a, brownianSupremumEndpointDensity t (x,y)) =
      ∫⁻ y in Iic b, gaussianPDF 0 t (2*a-y) := by
    apply setLIntegral_congr_fun measurableSet_Iic
    intro y hy
    exact brownianJointDensity_inner_tail t ht a y ha (hy.trans hb)
  rw [he]
  exact gaussian_reflection_tail_lintegral t ht a b

/-- The density is supported on the source triangle, including its boundary. -/
theorem brownianJointDensityMeasure_support (t : ℝ≥0) :
    ∀ᵐ p ∂brownianSupremumEndpointDensityMeasure t, 0 ≤ p.1 ∧ p.2 ≤ p.1 := by
  apply ae_iff.mpr
  change brownianSupremumEndpointDensityMeasure t brownianJointDensitySupportᶜ = 0
  rw [brownianSupremumEndpointDensityMeasure,
    withDensity_apply _ measurable_brownianJointDensitySupport.compl]
  have he : brownianSupremumEndpointDensity t =ᵐ[volume.restrict brownianJointDensitySupportᶜ]
      (fun _ => (0 : ℝ≥0∞)) := by
    filter_upwards [ae_restrict_mem measurable_brownianJointDensitySupport.compl] with p hp
    exact Set.indicator_of_notMem hp _
  rw [lintegral_congr_ae he, lintegral_zero]
end ProSto.Brownian
