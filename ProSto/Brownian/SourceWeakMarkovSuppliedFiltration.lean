import ProSto.Brownian.EnglishBrownianMarkovWeakCompanion
import ProSto.Brownian.EnglishBrownianNaturalZeroStartCompanion
import ProSto.Brownian.BrownianConditionalIndependenceNormalization
import ProSto.Brownian.SourceBrownianWeakRestrictedShift

/-! French weak Markov source statement with its supplied filtration. The
initial state is arbitrary and the entire future increment path is independent
of the supplied past. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Brownian

theorem IsSourceFilteredBrownianFromStart.deterministic_weak_markov {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (s : ℝ≥0) :
    IsFrenchSourceBrownian d P (sourceShiftedBrownian B s) ∧
    (∀ ω, sourceShiftedBrownian B s 0 ω = 0) ∧
    Indep (MeasurableSpace.comap (fun ω t => sourceShiftedBrownian B s t ω) inferInstance) (F s) P := by
  let Y := sourceBrownianDeterministicShift B s
  have hm (t : ℝ≥0) := (hB.adapted t).mono (F.le t) le_rfl
  have hY : Measurable Y := Measurable.of_eval fun t => (hm _).sub (hm _)
  let ν := P.map (sourceBrownianDeterministicShift B 0)
  have hpath (A : Set Ω) (hA : MeasurableSet[F s] A) :
      (P.restrict (A ∩ univ)).map Y = P (A ∩ univ) • ν := by
    simpa only [inter_univ] using filtered_stationary_weak_restricted_shift P F B hB.adapted
      (sourceBrownianGaussian d) hB.increment_indep_le (fun t u htu => (hB.increment_law_le t u htu).map_eq) s A hA
  have hi := (brownian_conditional_independence_of_restricted_maps (F s) P (F.le s) univ MeasurableSet.univ
    Y hY.aemeasurable ν hpath (by simp)).2
  refine ⟨hB.isEnglishSourceBrownian.shift_isFrench s,sourceShiftedBrownian_zero B s,?_⟩
  have he : (fun ω t => sourceShiftedBrownian B s t ω) = Y := by funext ω t; rfl
  rw [he]
  simpa only [cond_univ] using hi

end ProSto.Brownian
