import ProSto.Poisson.SourcePoissonNaturalPast
import Mathlib.Probability.Process.Stopping

/-! Source `strong:markov:pp`: the exact natural filtration of the actual
counting process, with no completed/right-continuous enlargement. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem sourcePoissonIidPastSigma_mono {Ω : Type*} (E : ℕ → Ω → ℝ) :
    Monotone (sourcePoissonIidPastSigma E) := by
  intro s t hst
  apply iSup_le
  intro u
  exact le_iSup_of_le (⟨u.val, u.prop.trans hst⟩ : {v : ℝ≥0 // v ≤ t}) le_rfl

theorem sourcePoissonIidPastSigma_le {Ω : Type*} [MeasurableSpace Ω]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (s : ℝ≥0) :
    sourcePoissonIidPastSigma E s ≤ ‹MeasurableSpace Ω› := by
  apply iSup_le
  intro u
  exact ((measurable_sourcePoissonCount u.val).comp (Measurable.of_eval hE)).comap_le

def sourcePoissonNaturalFiltration {Ω : Type*} [MeasurableSpace Ω]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) : Filtration ℝ≥0 ‹MeasurableSpace Ω› where
  seq := sourcePoissonIidPastSigma E
  mono' := sourcePoissonIidPastSigma_mono E
  le' := sourcePoissonIidPastSigma_le E hE

end ProSto.Poisson
