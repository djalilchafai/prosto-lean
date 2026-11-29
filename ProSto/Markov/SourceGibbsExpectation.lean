import ProSto.Markov.SourceBoltzmannGibbsLaw

/-! Expectation, the law integral, and the atomic sum for the original observation. -/
open MeasureTheory
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

theorem original_countable_test_expectation (P : Measure Ω) (μ : Measure E) (X : Ω → E)
    (mX : AEMeasurable X P) (law : P.map X = μ) (f : E → ℝ) (integrable : Integrable f μ) :
    (∫ ω, f (X ω) ∂P) = ∫ x, f x ∂μ ∧
      (∫ x, f x ∂μ) = ∑' x, f x * μ.real {x} := by
  constructor
  · rw [←law, integral_map mX (measurable_of_countable f).aestronglyMeasurable]
  · simpa only [smul_eq_mul,mul_comm] using integral_countable integrable

end ProSto.Markov
