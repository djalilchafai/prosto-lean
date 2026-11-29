import ProSto.Martingales.ContinuousLocalRawContinuousVersion
import ProSto.Martingales.ContinuousLocalBoundedMartingale
import ProSto.Martingales.ContinuousLocalUncenteredLocalization

/-! Generic prerequisites for French ch-brownien.tex848–851. Ordinary actual
continuous local-martingale inputs give the centered source interface and a
constructed raw-continuous auxiliary model, without adding initial moments,
completeness or usualness assumptions. The general bracket-existence theorem,
intrinsic/QV equivalence, and divergence-event SLLN are still OPEN. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)

/-- Actual ordinary local-martingale inputs are transported constructively;
no auxiliary-space, version, localization, or convergence contract is assumed. -/
theorem continuousLocal_ordinary_source_auxiliary_model (hm : StronglyAdapted F M)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hM : Locally (fun X => Martingale X F P) F M P) :
    IsSourceContinuousLocalMartingale F P M ∧
    ∃ N : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
      StronglyAdapted (continuousLocalCompletedAugmentedFiltration P F) N ∧
      (∀ ω, Continuous (fun t => N t ω)) ∧
      IsSourceContinuousLocalMartingale (continuousLocalCompletedAugmentedFiltration P F) P.completion N ∧
      (∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, M t ω=N t ω) := by
  have hs := continuousLocal_of_mathlib_locally hm hc hM
  exact ⟨hs,continuousLocal_completed_raw_continuous_version P F M hs⟩

/-- A bounded ordinary continuous local martingale is a genuine martingale
on its ORIGINAL probability space and filtration. This bounded prerequisite
does not replace the full unbounded source SLLN. -/
theorem continuousLocal_ordinary_bounded_isMartingale (hm : StronglyAdapted F M)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hM : Locally (fun X => Martingale X F P) F M P)
    (K : ℝ) (hb : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K) : Martingale M F P :=
  continuousLocal_bounded_isMartingale (continuousLocal_of_mathlib_locally hm hc hM) K hb

end
end ProSto.Martingales
