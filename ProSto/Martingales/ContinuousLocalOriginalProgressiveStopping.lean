import ProSto.Martingales.ContinuousLocalIntrinsicExistenceVersionTransport
import ProSto.Martingales.ContinuousLocalAEStoppedMartingale
import ProSto.Martingales.ContinuousLocalStoppedLiminfAdaptation

/-! Actual original-filtration progressive/localized models and stopped true
martingales from primitive source data, with no completeness or raw-continuity
premise. Intrinsic existence is exactly equivalent to that of the constructed
progressive version; it is not proved here. Actual raw stopped values of the
unmodified input are not asserted strongly adapted merely from AE equality. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_original_progressive_local_model {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    ∃ N : ℝ≥0 → Ω → ℝ, IsStronglyProgressive F N ∧
      IsSourceContinuousLocalMartingale F P N ∧ (∀ ω, N 0 ω=M 0 ω) ∧
      (∀ᵐ ω ∂P, ∀ t, M t ω=N t ω) ∧
      (∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime F τ → StronglyAdapted F (stoppedProcess N τ)) ∧
      ((∃ A, IsSourceContinuousBracket F P M A) ↔ ∃ C, IsSourceContinuousBracket F P N C) := by
  have hv := continuousLocal_original_progressive_source_version P F M hM
  refine ⟨continuousLocal_originalProgressiveVersion M,hv.1,hv.2.1,hv.2.2.2,hv.2.2.1,?_,?_⟩
  · intro τ hτ
    exact hv.1.stronglyAdapted_stoppedProcess hτ
  · exact continuousLocal_progressive_intrinsic_existence_iff P F M hM

 theorem continuousLocal_original_progressive_stopped_martingale {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    Martingale (stoppedProcess (continuousLocal_originalProgressiveVersion M) τ) F P ∧
      (∀ᵐ ω ∂P, ∀ t, stoppedProcess M τ t ω=
        stoppedProcess (continuousLocal_originalProgressiveVersion M) τ t ω) ∧
      ∀ t, Integrable (stoppedProcess M τ t) P := by
  have hp := continuousLocal_originalProgressiveVersion_progressive F M hM.stronglyAdapted
  have he := continuousLocal_originalProgressiveVersion_eq_ae P M hc
  have hN : Martingale (continuousLocal_originalProgressiveVersion M) F P :=
    hM.congr hp.stronglyAdapted (fun t => he.mono (fun ω hω => hω t))
  have hNc : ∀ᵐ ω ∂P, Continuous (fun t => continuousLocal_originalProgressiveVersion M t ω) := by
    filter_upwards [hc,he] with ω hcω hω
    exact hcω.congr hω
  refine ⟨continuousLocal_ae_stopped_martingale P F _ hN hNc τ hτ
    (hp.stronglyAdapted_stoppedProcess hτ),?_,?_⟩
  · filter_upwards [he] with ω hω
    intro t
    unfold stoppedProcess
    exact hω _
  · exact continuousLocal_ae_stopped_integrable P F M hM hc τ hτ

end
end ProSto.Martingales
