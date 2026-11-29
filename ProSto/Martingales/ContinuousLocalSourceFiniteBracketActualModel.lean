import ProSto.Martingales.ContinuousLocalSourceStoppedBrownianQVLimit
import ProSto.Martingales.ContinuousLocalSourceQuadraticVariation
import ProSto.Martingales.ContinuousLocalSourceMathlibLocalization
import ProSto.Martingales.ContinuousLocalSourceInitialShift

/-! The English omitted-event boundary is witnessed by an actual source
Brownian motion stopped at one, with an actual all-mesh quadratic variation.
The general French continuous-local-martingale SLLN and generic bracket
existence/equivalence remain OPEN; they are not replaced by this model. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

lemma continuousSourceStoppedBrownian_quadraticVariation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsSourceFilteredBrownian 1 P F B) (c : ℝ≥0) :
    IsSourceContinuousQuadraticVariation F P (continuousSourceStoppedBrownian B c)
      (continuousSourceStoppedBrownianClock c) := by
  have hA := continuousSourceStoppedBrownian_intrinsic_bracket hB c
  exact ⟨hA.adapted,hA.continuous_ae,hA.zero_ae,hA.monotone_ae,
    continuousSourceStoppedBrownian_actual_QV hB c⟩

/-- Actual constructed positive-dimensional Brownian probability space and
its natural filtration. The clock is the genuine all-mesh quadratic variation,
unique up to indistinguishability, and the unqualified ratio limit fails AE. -/
theorem continuousLocalSLLN_english_missing_event_actual_counterexample :
    let P := brownianSourceVectorProbability 1
    let F := brownianSourceVectorFiltration 1
    let B := brownianSourceVectorModel 1
    let M := continuousSourceStoppedBrownian B 1
    let A := continuousSourceStoppedBrownianClock (Ω := BrownianSourceVectorSample 1) 1
    Martingale M F P ∧ IsSourceContinuousLocalMartingale F P M ∧
    IsSourceContinuousBracket F P M A ∧ IsSourceContinuousQuadraticVariation F P M A ∧
    IsStoppingTime F (fun _ => (1 : WithTop ℝ≥0)) ∧
    (∀ ω, Tendsto (fun t => A t ω) atTop (𝓝 1)) ∧
    (∀ᵐ ω ∂P, ¬ Tendsto (fun t => M t ω/A t ω) atTop (𝓝 0)) ∧
    ¬ (∀ᵐ ω ∂P, Tendsto (fun t => M t ω/A t ω) atTop (𝓝 0)) := by
  dsimp only
  have hB := brownian_source_vector_model 1
  have hBoundary := continuousSourceStoppedBrownian_intrinsic_finite_bracket_boundary hB
  refine ⟨continuousSourceStoppedBrownian_martingale hB 1,hBoundary.1,hBoundary.2.1,
    continuousSourceStoppedBrownian_quadraticVariation hB 1,isStoppingTime_const _ _,
    hBoundary.2.2.1,hBoundary.2.2.2,?_⟩
  intro hyes
  obtain ⟨ω,hno,hy⟩ := (hBoundary.2.2.2.and hyes).exists
  exact hno hy

end
end ProSto.Martingales
