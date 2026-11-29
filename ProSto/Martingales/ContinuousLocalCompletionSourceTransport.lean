import ProSto.Martingales.ContinuousLocalCompletionFiltration
import ProSto.Martingales.ContinuousLocalSourceQuadraticVariation

/-! Exact original-space transport for the continuous-local source class,
intrinsic brackets and actual quadratic variations. The auxiliary completion
is constructed from the given probability measure; it is not an additional
source hypothesis. Final AE statements transfer for arbitrary path predicates. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) {M A : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma continuousLocalCompletion_ae_iff (p : Ω → Prop) :
    (∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, p ω) ↔ ∀ᵐ ω ∂P, p ω := Iff.rfl

/-- Localization is transported through the original actual stopping times,
not through an assumed new localization or a target convergence contract. -/
theorem continuousLocalCompletion_isLocal (hM : IsSourceContinuousLocalMartingale F P M) :
    IsSourceContinuousLocalMartingale (continuousLocalCompletionFiltration P F) P.completion
      (fun t (ω : NullMeasurableSpace Ω P) => M t ω) := by
  rcases hM with ⟨hm,hc,L,hL⟩
  let Lc : SourceContinuousLocalizingSequence (continuousLocalCompletionFiltration P F) P.completion := {
    time := fun n ω => L.time n ω
    stopping := L.stopping
    monotone_ae := L.monotone_ae
    diverges_ae := L.diverges_ae }
  refine ⟨hm,hc,Lc,?_⟩
  intro n
  exact continuousLocalCompletion_martingale P F
    (stoppedProcess (fun t ω => M t ω-M 0 ω) (L.time n)) (hL n)

theorem continuousLocalCompletion_intrinsicBracket (hA : IsSourceContinuousBracket F P M A) :
    IsSourceContinuousBracket (continuousLocalCompletionFiltration P F) P.completion
      (fun t (ω : NullMeasurableSpace Ω P) => M t ω) (fun t ω => A t ω) := by
  exact ⟨continuousLocalCompletion_isLocal P F hA.local_martingale,hA.adapted,hA.continuous_ae,
    hA.zero_ae,hA.monotone_ae,continuousLocalCompletion_isLocal P F hA.compensated_local⟩

omit [IsProbabilityMeasure P] in
theorem continuousLocalCompletion_quadraticVariation
    (hA : IsSourceContinuousQuadraticVariation F P M A) :
    IsSourceContinuousQuadraticVariation (continuousLocalCompletionFiltration P F) P.completion
      (fun t (ω : NullMeasurableSpace Ω P) => M t ω) (fun t ω => A t ω) := by
  exact ⟨hA.adapted,hA.continuous_ae,hA.zero_ae,hA.monotone_ae,hA.mesh_limit⟩

end
end ProSto.Martingales
