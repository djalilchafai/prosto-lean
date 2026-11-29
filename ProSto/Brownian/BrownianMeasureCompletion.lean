import Mathlib.Probability.BrownianMotion.Basic

/-! Completing a Brownian probability space preserves every actual finite law
and the same AE path event. This lets auxiliary hitting-time proofs avoid
adding a completeness premise to source statements which do not print one. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

lemma brownian_completion_identity_measurePreserving {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) :
    @MeasurePreserving (NullMeasurableSpace Ω P) Ω inferInstance mΩ id P.completion P := by
  have hm : @Measurable (NullMeasurableSpace Ω P) Ω inferInstance mΩ id := by
    intro A hA
    exact hA.nullMeasurableSet
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA]
  rfl

lemma brownian_completion_isProbability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : IsProbabilityMeasure P.completion :=
  (brownian_completion_identity_measurePreserving P).hasLaw.isProbabilityMeasure

lemma brownian_completion_isBrownian {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    @IsBrownianReal (NullMeasurableSpace Ω P) inferInstance B P.completion where
  hasLaw I := (hB.hasLaw I).comp (brownian_completion_identity_measurePreserving P).hasLaw
  cont := hB.cont

lemma brownian_completion_eval_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    @Measurable (NullMeasurableSpace Ω P) ℝ inferInstance inferInstance (B t) :=
  (hm t).mono (fun _A hA => hA.nullMeasurableSet) le_rfl
end ProSto.Brownian
