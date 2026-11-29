import ProSto.Markov.SourceDynkinFiberCriterion

/-! Equality of fiber masses is exactly intertwining of the transition
operators with composition by the observation, French archive 1606–1608. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- Pointwise equivalence for arbitrary countable stochastic matrices and
observation. Nonnegative tests capture all singleton indicators; bounded real
tests also obey the associated linear averaging identity. -/
theorem dynkin_fiber_iff_intertwining {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSingletonClass E] [MeasurableSingletonClass F] [Countable E] [Countable F]
    (K : E → E → ℝ≥0∞) (Q : F → F → ℝ≥0∞) (f : E → F) :
    (∀ x b, transitionRowMeasure K x (f ⁻¹' {b}) = Q (f x) b) ↔
      ∀ x (g : F → ℝ≥0∞), (∫⁻ y, g (f y) ∂transitionRowMeasure K x) =
        ∫⁻ z, g z ∂transitionRowMeasure Q (f x) := by
  classical
  have hm : Measurable f := measurable_of_countable _
  constructor
  · intro h x g
    have hrow : (transitionRowMeasure K x).map f = transitionRowMeasure Q (f x) := by
      apply Measure.ext_of_singleton
      intro b
      rw [Measure.map_apply hm (measurableSet_singleton _),source_transitionRowMeasure_singleton,h]
    rw [←hrow,lintegral_map (measurable_of_countable g) hm]
  · intro h x b
    let g := ({b} : Set F).indicator (fun _ => (1:ℝ≥0∞))
    have he := h x g
    have hfun : (fun y => g (f y)) = (f ⁻¹' {b}).indicator (fun _ => (1:ℝ≥0∞)) := by
      funext y
      by_cases h : f y = b <;> simp [g,Set.indicator,h]
    rw [hfun,lintegral_indicator ((measurableSet_singleton _).preimage hm),lintegral_const,
      Measure.restrict_apply_univ,one_mul] at he
    dsimp only [g] at he
    rw [lintegral_indicator (measurableSet_singleton b),lintegral_const,Measure.restrict_apply_univ,
      one_mul,source_transitionRowMeasure_singleton] at he
    exact he

theorem dynkin_real_operator_intertwining {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSingletonClass E] [MeasurableSingletonClass F] [Countable E] [Countable F]
    (K : E → E → ℝ≥0∞) (Q : F → F → ℝ≥0∞) (f : E → F)
    (h : ∀ x b, transitionRowMeasure K x (f ⁻¹' {b}) = Q (f x) b) (x : E) (g : F → ℝ) :
    (∫ y, g (f y) ∂transitionRowMeasure K x) = ∫ z, g z ∂transitionRowMeasure Q (f x) := by
  have hm : Measurable f := measurable_of_countable _
  have hrow : (transitionRowMeasure K x).map f = transitionRowMeasure Q (f x) := by
    apply Measure.ext_of_singleton
    intro b
    rw [Measure.map_apply hm (measurableSet_singleton _),source_transitionRowMeasure_singleton,h]
  rw [←hrow,integral_map hm.aemeasurable (measurable_of_countable g).aestronglyMeasurable]

end ProSto.Markov
