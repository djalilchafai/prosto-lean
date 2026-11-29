import ProSto.Brownian.BrownianSourceVectorFiltered
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! The actual continuous path space with its cylindrical sigma algebra,
and the pushforward of the constructed Brownian model. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

abbrev SourceWienerPath (d : ℕ) := C(ℝ≥0, Fin d → ℝ)

def sourceWienerEvaluation (d : ℕ) (t : ℝ≥0) (w : SourceWienerPath d) : Fin d → ℝ := w t

theorem sourceWienerEvaluation_measurable (d : ℕ) (t : ℝ≥0) :
    Measurable (sourceWienerEvaluation d t) := ContinuousMap.measurable_eval t

theorem sourceWiener_cylindrical_sigma (d : ℕ) :
    (inferInstance : MeasurableSpace (SourceWienerPath d)) =
      ⨆ t : ℝ≥0, MeasurableSpace.comap (sourceWienerEvaluation d t) inferInstance :=
  ContinuousMap.measurableSpace_eq_iSup_comap_eval

def sourceWienerModelPath (d : ℕ) (ω : BrownianSourceVectorSample d) : SourceWienerPath d :=
  ⟨fun t => brownianSourceVectorModel d t ω, brownianSourceVectorModel_continuous d ω⟩

theorem sourceWienerModelPath_measurable (d : ℕ) : Measurable (sourceWienerModelPath d) :=
  ContinuousMap.measurable_iff_eval.mpr (brownianSourceVectorModel_measurable d)

def sourceWienerMeasure (d : ℕ) : Measure (SourceWienerPath d) :=
  (brownianSourceVectorProbability d).map (sourceWienerModelPath d)

instance sourceWienerMeasure_probability (d : ℕ) : IsProbabilityMeasure (sourceWienerMeasure d) :=
  (Measure.isProbabilityMeasure_map_iff (sourceWienerModelPath_measurable d).aemeasurable).mpr inferInstance

theorem sourceWienerModelPath_hasLaw (d : ℕ) :
    HasLaw (sourceWienerModelPath d) (sourceWienerMeasure d) (brownianSourceVectorProbability d) :=
  ⟨(sourceWienerModelPath_measurable d).aemeasurable,rfl⟩

theorem sourceWienerEvaluation_zero_ae (d : ℕ) :
    ∀ᵐ w ∂sourceWienerMeasure d, sourceWienerEvaluation d 0 w=0 := by
  exact (ae_map_iff (sourceWienerModelPath_measurable d).aemeasurable
    (measurableSet_eq_fun (sourceWienerEvaluation_measurable d 0) measurable_const)).mpr
      (brownianSourceVectorModel_zero_ae d)

theorem sourceWienerEvaluation_increment_law (d : ℕ) (s t : ℝ≥0) (hst : s<t) :
    HasLaw (fun w : SourceWienerPath d => sourceWienerEvaluation d t w-sourceWienerEvaluation d s w)
      (sourceBrownianGaussian d (t-s)) (sourceWienerMeasure d) := by
  refine ⟨((sourceWienerEvaluation_measurable d t).sub (sourceWienerEvaluation_measurable d s)).aemeasurable,?_⟩
  have hm : Measurable (fun w : SourceWienerPath d => sourceWienerEvaluation d t w-sourceWienerEvaluation d s w) :=
    (sourceWienerEvaluation_measurable d t).sub (sourceWienerEvaluation_measurable d s)
  rw [sourceWienerMeasure, Measure.map_map hm
      (sourceWienerModelPath_measurable d)]
  exact (brownianSourceVectorModel_increment_law d s t hst).map_eq

end ProSto.Brownian
