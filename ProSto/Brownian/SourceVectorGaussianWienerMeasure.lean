import ProSto.Brownian.SourceGaussianWienerPathLaw
import ProSto.Brownian.WienerSourcePathSpace

/-! Gaussianity of the canonical vector Wiener measure for every continuous
linear functional on the full compact-open path space. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology
noncomputable section
namespace ProSto.Brownian

private def includePath {d : ℕ} (i : Fin d) : C(ℝ≥0, ℝ) →L[ℝ] SourceWienerPath d :=
  (ContinuousLinearMap.single ℝ (fun _ : Fin d => ℝ) i).compLeftContinuous ℝ ℝ≥0

private theorem includePath_apply {d : ℕ} (i : Fin d) (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) (j : Fin d) :
    includePath i w t j = if i = j then w t else 0 := by
  change (Pi.single i (w t) : Fin d → ℝ) j = _
  by_cases h : i = j
  · subst j
    simp
  · simp [h]

/-- Every compact-open continuous real linear observation of the actual
vector Wiener path has a (possibly degenerate) Gaussian law. -/
theorem source_wiener_vector_measure_isGaussian (d : ℕ) : IsGaussian (sourceWienerMeasure d) := by
  classical
  let := donskerWienerMeasure_isGaussian
  apply isGaussian_of_isGaussian_map
  intro L
  let F := fun (i : Fin d) (x : PreBrownianNormalSample) => L (includePath i (donskerBrownianModelPath x))
  have hF (i : Fin d) : Measurable (F i) :=
    (L.continuous.comp (includePath i).continuous).measurable.comp donskerBrownianModelPath_measurable
  have hpi : iIndepFun (fun (i : Fin d) (ω : BrownianSourceVectorSample d) => F i (ω i))
      (brownianSourceVectorProbability d) := iIndepFun_pi fun i => (hF i).aemeasurable
  have hcomponent (i : Fin d) : HasGaussianLaw (fun ω : BrownianSourceVectorSample d => F i (ω i))
      (brownianSourceVectorProbability d) := by
    have hs : HasLaw donskerBrownianModelPath donskerWienerMeasure preBrownianNormalProduct :=
      ⟨donskerBrownianModelPath_measurable.aemeasurable, rfl⟩
    have h := hs.fun_comp (measurePreserving_eval (fun _ : Fin d => preBrownianNormalProduct) i).hasLaw
    let A : C(ℝ≥0, ℝ) →L[ℝ] ℝ := L.comp (includePath i)
    have hA : HasLaw A (donskerWienerMeasure.map A) donskerWienerMeasure :=
      ⟨A.continuous.measurable.aemeasurable, rfl⟩
    let := isGaussian_map_of_measurable (μ := donskerWienerMeasure) A.continuous.measurable
    exact (hA.fun_comp h).hasGaussianLaw
  have he (ω : BrownianSourceVectorSample d) :
      sourceWienerModelPath d ω = ∑ i, includePath i (donskerBrownianModelPath (ω i)) := by
    ext t j
    simp [ContinuousMap.sum_apply, Finset.sum_apply, includePath_apply, sourceWienerModelPath,
      brownianSourceVectorModel, donskerBrownianModelPath]
  have hs := hpi.hasGaussianLaw_fun_sum hcomponent
  rw [sourceWienerMeasure, Measure.map_map L.continuous.measurable (sourceWienerModelPath_measurable d)]
  convert hs.isGaussian_map using 2
  funext ω
  simp [he, F]

/-- The continuous vector path space has infinite algebraic dimension in
every positive dimension; its dimension-zero counterpart is a singleton. -/
theorem source_wiener_vector_path_dimension (d : ℕ) :
    (0 < d → ¬ FiniteDimensional ℝ (SourceWienerPath d)) ∧
    (d = 0 → Subsingleton (SourceWienerPath d)) := by
  constructor
  · intro hd hfinite
    let i : Fin d := ⟨0, hd⟩
    have hinj : Function.Injective (includePath i) := by
      intro f g h
      ext t
      simpa only [includePath_apply, ite_true] using congrArg (fun v : SourceWienerPath d => v t i) h
    let := hfinite
    exact real_path_space_not_finiteDimensional (FiniteDimensional.of_injective (includePath i).toLinearMap hinj)
  · rintro rfl
    infer_instance

end ProSto.Brownian
