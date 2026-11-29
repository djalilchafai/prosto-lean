import ProSto.Brownian.EnglishStrongMarkovNullConditioningBoundary
import ProSto.Brownian.EnglishSupremumRawMeasurabilityBoundary
import ProSto.Brownian.EnglishReflectionZeroTimeProofBoundary

/-! Labelled D14/D15/D16 source resolutions only.
English983–996 omits the positive finite-stop conditioning probability kept
in French999–1012. English1095–1110 omits completion for raw supremum
measurability, present in French1113–1129. English1121–1173 omits the
positive-time restriction in the closed-event split kept in French1140–1191.
The existing unbounded AE strong-Markov and full reflection-law companions
are retained; no D07 continuity, D17+, region or group closure is asserted. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

open EnglishNullStop in
theorem english_strongMarkov_null_conditioning_source_counterexample :
    IsSourceFilteredBrownian 1 P F B ∧ IsFrenchSourceBrownian 1 P B ∧
    (∀ ω, Continuous (fun t => B t ω)) ∧ IsStoppingTime F stop ∧
    finiteEvent.Nonempty ∧ MeasurableSet finiteEvent ∧ P finiteEvent=0 ∧
    ProbabilityTheory.cond P finiteEvent=0 ∧
    ¬HasLaw (sourceBrownianStoppedShift B stop) (P.map (fun ω t => B t ω))
      (ProbabilityTheory.cond P finiteEvent) ∧
    ¬HasLaw (fun ω => sourceBrownianStoppedShift B stop ω 1 0) (gaussianReal 0 1)
      (ProbabilityTheory.cond P finiteEvent) := EnglishNullStop.source_counterexample

/-- Exact accepted unbounded positive-conditioning companion. Raw stopped
measurability is not upgraded: the actual future is AE measurable and the
stopped value has a representative measurable for the literal stopping field. -/
theorem french_positive_conditioning_strong_markov_source_companion
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (d : ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hB : IsSourceFilteredBrownian d P F B)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (hpos : 0<P {ω | T ω<∞}) :
    AEMeasurable (sourceBrownianStoppedFuture B T) P ∧
    AEStronglyMeasurable[sourcePoissonStoppingSigma F T hT] (sourceBrownianStoppedValue B T) P ∧
    (∀ A : Set Ω, MeasurableSet[sourcePoissonStoppingSigma F T hT] A →
      (P.restrict (A∩{ω | T ω<∞})).map (sourceBrownianStoppedShift B T)=
        P (A∩{ω | T ω<∞}) • P.map (fun ω t => B t ω)) ∧
    HasLaw (sourceBrownianStoppedShift B T) (P.map (fun ω t => B t ω))
      (ProbabilityTheory.cond P {ω | T ω<∞}) ∧
    Indep (MeasurableSpace.comap (sourceBrownianStoppedShift B T) inferInstance)
      (sourcePoissonStoppingSigma F T hT) (ProbabilityTheory.cond P {ω | T ω<∞}) ∧
    IndepFun (sourceBrownianStoppedShift B T) (sourceBrownianStoppedValue B T)
      (ProbabilityTheory.cond P {ω | T ω<∞}) ∧
    (∀ᵐ ω ∂ProbabilityTheory.cond P {ω | T ω<∞}, Continuous (sourceBrownianStoppedShift B T ω)) ∧
    (∀ ω, sourceBrownianStoppedShift B T ω 0=0) :=
  bm_strong_markov_ae_companion d P F B hB T hT hpos

open EnglishRawSup in
theorem english_supremum_raw_measurability_source_counterexample :
    ∃ H : Set ℝ≥0, ∃ t : ℝ≥0, 0<t ∧
    IsSourceFilteredBrownian 1 P F (RawNondegenerateBoundary.B H) ∧
    IsFrenchSourceBrownian 1 P (RawNondegenerateBoundary.B H) ∧
    (∀ ω, BddAbove ((fun s => scalar H s ω) '' Icc (0 : ℝ≥0) t)) ∧
    ¬Measurable (pathSupremum (B := scalar H) t) ∧
    AEMeasurable (pathSupremum (B := scalar H) t) P ∧
    ¬Measurable[F t] (pathSupremum (B := scalar H) t) ∧
    ¬P.IsComplete ∧ ¬BrownianCompleteFiltration P F := EnglishRawSup.source_counterexample

open EnglishReflectionZero in
theorem english_reflection_closed_zero_time_source_counterexample :
    IsSourceFilteredBrownian 1 P (sourceWienerFiltration 1) (sourceWienerEvaluation 1) ∧
    IsFrenchSourceBrownian 1 P (sourceWienerEvaluation 1) ∧
    P maximumEvent=1 ∧ P lowerEvent=1 ∧ P upperEvent=1 ∧
    P maximumEvent≠P lowerEvent+P upperEvent ∧
    P.map (pathSupremum (B := B) 0)=Measure.dirac (0 : ℝ) ∧
    P.map (pathSupremum (B := B) 0)=P.map (fun ω => |B 0 ω|) := EnglishReflectionZero.source_counterexample

end ProSto.Brownian
