import ProSto.Brownian.SourceBrownianDimensionClassification
import ProSto.Markov.SourcePolyaLatticeClassification

/-! The dimension comparison for the original Brownian trajectory and simple
symmetric lattice walk. The two processes may live on different probability spaces. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

namespace ProSto.Brownian
open ProSto.Markov

variable {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} (hd : 0 < d) {B : ℝ≥0 → Ω → Fin d → ℝ}
  (hB : IsEnglishSourceBrownian d P B) (S : SourceMarkovProcess Λ (Fin d → ℤ))
  (hK : S.transition = fun x y => latticeWalkStepKernel d hd x {y})

include hd hB hK

/-- In dimensions one and two Brownian paths revisit every neighborhood of
their original position at arbitrarily late times. The lattice walk returns
to its original site infinitely often. -/
theorem source_brownian_lattice_low_dimension_comparison (hlow : d ≤ 2) :
    (∀ᵐ ω ∂P, ∀ U ∈ 𝓝 (B 0 ω), ∃ᶠ t : ℝ≥0 in atTop, B t ω ∈ U) ∧
      (∀ᵐ ω ∂S.measure, {n : ℕ | S.trajectory ω n = S.trajectory ω 0}.Infinite) := by
  refine ⟨source_brownian_low_dimension_recurrence (by omega) hB, ?_⟩
  exact ((polya_lattice_walk_visits_and_escape d hd S hK).1 hlow).mono fun ω hω =>
    hω (S.trajectory ω 0)

/-- From dimension three onwards the Brownian path eventually leaves every
compact set, and the lattice walk eventually leaves every finite set. -/
theorem source_brownian_lattice_high_dimension_comparison (hhigh : 3 ≤ d) :
    (∀ᵐ ω ∂P, ∀ K : Set (Fin d → ℝ), IsCompact K → ∀ᶠ t : ℝ≥0 in atTop, B t ω ∉ K) ∧
      (∀ᵐ ω ∂S.measure, ∀ K : Finset (Fin d → ℤ), ∀ᶠ n in atTop, S.trajectory ω n ∉ K) := by
  exact ⟨(source_brownian_any_start_compact_escape hhigh hB).mono fun _ hω => hω.2,
    (polya_lattice_walk_visits_and_escape d hd S hK).2 hhigh⟩

end ProSto.Brownian
