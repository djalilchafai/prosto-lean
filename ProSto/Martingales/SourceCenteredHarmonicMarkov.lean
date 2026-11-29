import ProSto.Markov.MarkovGeneratorFullSourceTheorem

/-! Harmonic functions of the original countable-state Markov chain,
centered at their actual random initial value. -/
open MeasureTheory ProbabilityTheory ProSto.Markov
namespace ProSto.Martingales

theorem source_centered_harmonic_markov_martingale {Ω E : Type*} [MeasurableSpace Ω]
    [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (S : SourceMarkovProcess Ω E) (h : E → ℝ)
    (hi : ∀ n, Integrable (fun ω => h (S.trajectory ω n)) S.measure)
    (hh : ∀ y, sourceMarkovTransitionAverage S h y = h y) :
    Martingale (fun n ω => h (S.trajectory ω n) - h (S.trajectory ω 0))
      (sourceMarkovProcessFiltration S) S.measure := by
  classical
  let := S.probability
  have hI (n) : Integrable h (sourceMarkovMarginalLaw S n) := by
    rw [sourceMarkovMarginalLaw_eq_actual,integrable_map_measure (measurable_of_countable h).aestronglyMeasurable
      (sourceMarkovProcess_coordinate_measurable S n).aemeasurable]
    exact hi n
  have hM := (markovGenerator_full_source_theorem S h hI).2.2.2.2.1 hh
  exact hM.sub (martingale_const_fun _ _ (hM.stronglyMeasurable 0) (hi 0))

end ProSto.Martingales
