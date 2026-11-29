import ProSto.Markov.SourceIterativePathSimulation
import ProSto.Martingales.SourceDiscreteMartingaleCriteria

/-! French lines 1550–1553 and 1557–1559 compare ordinary real martingales
and order-one random recursions on arbitrary countable discrete state spaces. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval
noncomputable section
namespace ProSto.Markov

theorem chapter_real_martingale_criterion {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ m)
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable[F n] (X n)) (hI : ∀ n, Integrable (X n) P) :
    Martingale X F P ↔ ∀ n, P[X (n+1) | F n] =ᵐ[P] X n :=
  (ProSto.Martingales.source_martingale_successor_criteria P F X hX hI).1

/-- Every original countable-state source chain has a realization in law by
a single measurable first-order update, requiring no algebraic structure on
the state type. The two recursion equations hold for each input sequence. -/
theorem chapter_markov_first_order_representation {Ω E : Type*} [MeasurableSpace Ω]
    [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] (S : SourceMarkovProcess Ω E) :
    ∃ (f : ↑unitInterval → E) (g : E × ↑unitInterval → E),
      Measurable f ∧ Measurable g ∧
      (∀ u, recursivelySampledPath f g u 0 = f (u 0) ∧
        ∀ n, recursivelySampledPath f g u (n+1) =
          g (recursivelySampledPath f g u n,u (n+1))) ∧
      (∀ x, (volume : Measure ↑unitInterval).map (fun u => g (x,u)) =
        Measure.sum (fun y => S.transition x y • Measure.dirac y)) ∧
      uniformSequenceMeasure.map (recursivelySampledPath f g) = S.measure.map S.trajectory := by
  obtain ⟨f,g,hf,hg,_,hK,hlaw⟩ := successive_draws_reproduce_trajectory S
  exact ⟨f,g,hf,hg,recursivelySampledPath_equations f g,hK,hlaw⟩

end ProSto.Markov
