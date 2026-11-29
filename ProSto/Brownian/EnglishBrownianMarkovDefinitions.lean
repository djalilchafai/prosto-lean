import ProSto.Brownian.EnglishBrownianInitialDefinitions
import Mathlib.Probability.ConditionalExpectation

/-! Two distinct readings of English255–265/978–981. Natural Markov means
that the conditional expectation of every bounded Borel future-state test
from the full natural past agrees with conditioning on the current state.
This permits time-inhomogeneous transitions. The separate Brownian-transition
reading specifies the Gaussian heat transition and is stronger. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

abbrev sourceMarkovCurrentSigma {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (B : ℝ≥0 → Ω → Fin d → ℝ) (s : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (B s) inferInstance

def SourceNaturalBoundedTestMarkov {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀t, Measurable (B t)) : Prop :=
  ∀ s t : ℝ≥0, s≤t → ∀ f : (Fin d → ℝ) → ℝ, Measurable f →
    ∀ C : ℝ, (∀x, ‖f x‖ ≤ C) →
    P[(fun ω => f (B t ω)) | Filtration.natural B (fun t => (hm t).stronglyMeasurable) s] =ᵐ[P]
      P[(fun ω => f (B t ω)) | sourceMarkovCurrentSigma B s]

def SourceNaturalBrownianTransition {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀t, Measurable (B t)) : Prop :=
  ∀ s t : ℝ≥0, s≤t → ∀ f : (Fin d → ℝ) → ℝ, Measurable f →
    ∀ C : ℝ, (∀x, ‖f x‖ ≤ C) →
    P[(fun ω => f (B t ω)) | Filtration.natural B (fun t => (hm t).stronglyMeasurable) s] =ᵐ[P]
      fun ω => ∫ z, f (B s ω+z) ∂sourceBrownianGaussian d (t-s)

def englishMarkovArctanTest (x : Fin 1 → ℝ) : ℝ := Real.arctan (x 0)

theorem englishMarkovArctanTest_measurable : Measurable englishMarkovArctanTest := by
  exact Real.continuous_arctan.measurable.comp (measurable_pi_apply (0 : Fin 1))

theorem englishMarkovArctanTest_bound (x : Fin 1 → ℝ) :
    ‖englishMarkovArctanTest x‖ ≤ Real.pi/2 := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩

end ProSto.Brownian
