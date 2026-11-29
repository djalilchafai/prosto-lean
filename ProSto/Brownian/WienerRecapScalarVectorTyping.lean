import ProSto.Brownian.WienerRecapVectorCompletedCompanion

/-! Explicit scalar/one-dimensional and dimension-zero readings of the
archived recap. These do not silently assign an isotropic covariance to
an arbitrary vector input driven by one scalar Brownian motion. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal InnerProductSpace BigOperators Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)

lemma wienerRecap_scalar_norm_energy (f : SourceWienerHilbert) :
    ‖f‖^2=∫ t, (f t)^2 ∂sourceWienerTimeMeasure := by
  rw [← real_inner_self_eq_norm_sq,sourceWienerHilbert_inner_integral]
  apply integral_congr_ae
  filter_upwards with t
  exact (pow_two (f t)).symm

lemma wienerRecap_scalar_energy_law (f : SourceWienerHilbert) :
    HasLaw (sourceWienerVariable P B hB f)
      (gaussianReal 0 (Real.toNNReal (∫ t, (f t)^2 ∂sourceWienerTimeMeasure))) P := by
  have hv : ‖f‖₊^2=Real.toNNReal (∫ t, (f t)^2 ∂sourceWienerTimeMeasure) := by
    apply NNReal.eq
    rw [NNReal.coe_pow,coe_nnnorm,Real.coe_toNNReal _ (integral_nonneg (fun t => sq_nonneg (f t)))]
    exact wienerRecap_scalar_norm_energy f
  rw [← hv]
  exact sourceWienerVariable_law P B hB f

lemma wienerRecap_one_dimensional_energy_law
    {g : ℝ → EuclideanSpace ℝ (Fin 1)} (hg : MemLp g 2 sourceWienerTimeMeasure) :
    HasLaw (fun ω => wienerRecapVectorIntegral P B hB hg ω 0)
      (gaussianReal 0 (Real.toNNReal (∫ t, ‖g t‖^2 ∂sourceWienerTimeMeasure))) P := by
  have he : (∫ t, (wienerRecapCoordinate hg 0 t)^2 ∂sourceWienerTimeMeasure)=
      ∫ t, ‖g t‖^2 ∂sourceWienerTimeMeasure := by
    rw [← wienerRecap_scalar_norm_energy,← real_inner_self_eq_norm_sq,
      wienerRecapCoordinate_inner,wienerRecapVector_energy_trace hg]
    simp
  have hh := wienerRecap_scalar_energy_law P B hB (wienerRecapCoordinate hg 0)
  rw [he] at hh
  exact hh

lemma wienerRecap_zero_dimensional_integral
    {g : ℝ → EuclideanSpace ℝ (Fin 0)} (hg : MemLp g 2 sourceWienerTimeMeasure) :
    wienerRecapVectorIntegral P B hB hg=(fun _ : Ω => 0) := by
  funext ω
  exact Subsingleton.elim _ _

lemma wienerRecap_zero_dimensional_energy
    (g : ℝ → EuclideanSpace ℝ (Fin 0)) :
    (∫ t, ‖g t‖^2 ∂sourceWienerTimeMeasure)=0 := by
  have he : g=(fun _ => 0) := funext (fun _ => Subsingleton.elim _ _)
  rw [he]
  simp

lemma wienerRecap_zero_dimensional_law
    {g : ℝ → EuclideanSpace ℝ (Fin 0)} (hg : MemLp g 2 sourceWienerTimeMeasure) :
    HasLaw (wienerRecapVectorIntegral P B hB hg) (Measure.dirac 0) P := by
  rw [wienerRecap_zero_dimensional_integral P B hB hg]
  exact ⟨aemeasurable_const,by simp⟩

end
end ProSto.Brownian
