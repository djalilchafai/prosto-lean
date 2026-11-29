import ProSto.Basics.TightnessValleePoussin
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Prokhorov's tightness theorem (remark "Tension et relative compacité")

Source: `ch-rappels.tex`, lines 1069–1085.

* Tightness of a family of probability measures, in the sense of the course's
  theorem `tension` (`IsTightFamily`, accepted module
  `ProSto.Basics.TightnessValleePoussin`), is equivalent on a Polish space with
  its Borel σ-algebra to relative compactness (compact closure) for the
  topology of narrow convergence (`ProbabilityMeasure E`, Mathlib's topology of
  convergence against bounded continuous functions).  The direction
  "tight ⇒ relatively compact" holds on every Hausdorff space.
* Practical use: a tight sequence (given through a potential `φ` as in the
  theorem `tension`) whose cluster values are unique converges narrowly.
* Bolzano–Weierstrass analogue: a tight sequence has a narrowly convergent
  subsequence (Polish case).
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace ProSto.Basics

section General

variable {ι E : Type*} [MeasurableSpace E] [TopologicalSpace E]

/-- The course's uniform tightness of a family coincides with Mathlib's
`IsTightMeasureSet` of its range. -/
theorem isTightFamily_iff_isTightMeasureSet_range (μ : ι → Measure E) :
    IsTightFamily μ ↔ IsTightMeasureSet (range μ) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro h ε hε
    by_cases hεt : ε = ∞
    · exact ⟨∅, isCompact_empty, by simp [hεt]⟩
    · obtain ⟨K, hK, hKμ⟩ := h ε hε.ne' hεt
      exact ⟨K, hK, by rintro _ ⟨i, rfl⟩; exact hKμ i⟩
  · intro h ε hε _
    obtain ⟨K, hK, hKμ⟩ := h ε (pos_iff_ne_zero.2 hε)
    exact ⟨K, hK, fun i => hKμ _ ⟨i, rfl⟩⟩

theorem isTightFamily_probability_iff (μ : ι → ProbabilityMeasure E) :
    IsTightFamily (fun i => (μ i : Measure E)) ↔
      IsTightMeasureSet {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ range μ} := by
  rw [isTightFamily_iff_isTightMeasureSet_range]
  have : range (fun i => (μ i : Measure E)) =
      {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ range μ} := by
    ext m
    simp
  rw [this]

variable [BorelSpace E] [T2Space E]

/-- Prokhorov, direction tight ⇒ relatively compact for narrow convergence,
valid on every Hausdorff space with its Borel σ-algebra. -/
theorem source_prokhorov_tight_imp_relativelyCompact (μ : ι → ProbabilityMeasure E)
    (h : IsTightFamily (fun i => (μ i : Measure E))) :
    IsCompact (closure (range μ)) :=
  isCompact_closure_of_isTightMeasureSet ((isTightFamily_probability_iff μ).1 h)

/-- Practical use (lines 1080–1083), in the general Hausdorff setting: if a
sequence of probability measures admits a potential `φ` as in the theorem
`tension` and has `ν` as its only cluster value, then it converges narrowly
to `ν`. -/
theorem source_prokhorov_potential_unique_clusterPt_tendsto
    (μ : ℕ → ProbabilityMeasure E)
    (hφ : HasCompactSublevelPotential (fun n => (μ n : Measure E)))
    (ν : ProbabilityMeasure E) (huniq : ∀ ν', MapClusterPt ν' atTop μ → ν' = ν) :
    Tendsto μ atTop (𝓝 ν) := by
  have hT : IsTightFamily (fun n => (μ n : Measure E)) :=
    (isTightFamily_iff_hasCompactSublevelPotential _).2 hφ
  exact (source_prokhorov_tight_imp_relativelyCompact μ hT).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (mem_range_self n))
    (fun ν' _ h => huniq ν' h)

end General

section Polish

variable {ι E : Type*} [MeasurableSpace E] [TopologicalSpace E] [PolishSpace E]
  [BorelSpace E]

/-- **Prokhorov's theorem** (lines 1069–1079): on a Polish space with its Borel
σ-algebra, a family of probability measures is tight iff it is relatively
compact for the topology of narrow convergence. -/
theorem source_prokhorov (μ : ι → ProbabilityMeasure E) :
    IsTightFamily (fun i => (μ i : Measure E)) ↔ IsCompact (closure (range μ)) := by
  refine ⟨source_prokhorov_tight_imp_relativelyCompact μ, fun h => ?_⟩
  rw [isTightFamily_probability_iff]
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  exact isTightMeasureSet_of_isCompact_closure h

/-- Same statement for a set of probability measures. -/
theorem source_prokhorov_set (S : Set (ProbabilityMeasure E)) :
    IsTightMeasureSet {((ν : ProbabilityMeasure E) : Measure E) | ν ∈ S} ↔
      IsCompact (closure S) := by
  refine ⟨isCompact_closure_of_isTightMeasureSet, fun h => ?_⟩
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  exact isTightMeasureSet_of_isCompact_closure h

/-- Bolzano–Weierstrass analogue (line 1084): a tight sequence of probability
measures on a Polish space has a narrowly convergent subsequence. -/
theorem source_prokhorov_tight_exists_convergent_subseq (μ : ℕ → ProbabilityMeasure E)
    (h : IsTightFamily (fun n => (μ n : Measure E))) :
    ∃ ν : ProbabilityMeasure E, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (μ ∘ ψ) atTop (𝓝 ν) := by
  obtain ⟨ν, -, ψ, hψ, hlim⟩ := ((source_prokhorov μ).1 h).tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  exact ⟨ν, ψ, hψ, hlim⟩

/-- Practical use (lines 1080–1083), with cluster values understood as limits
of subsequences: a sequence of probability measures on a Polish space that
admits a potential `φ` as in the theorem `tension` and whose subsequential
narrow limits are all equal converges narrowly. -/
theorem source_prokhorov_potential_unique_subseq_limit_converges
    (μ : ℕ → ProbabilityMeasure E)
    (hφ : HasCompactSublevelPotential (fun n => (μ n : Measure E)))
    (huniq : ∀ (ν₁ ν₂ : ProbabilityMeasure E) (ψ₁ ψ₂ : ℕ → ℕ), StrictMono ψ₁ → StrictMono ψ₂ →
      Tendsto (μ ∘ ψ₁) atTop (𝓝 ν₁) → Tendsto (μ ∘ ψ₂) atTop (𝓝 ν₂) → ν₁ = ν₂) :
    ∃ ν : ProbabilityMeasure E, Tendsto μ atTop (𝓝 ν) := by
  have hT : IsTightFamily (fun n => (μ n : Measure E)) :=
    (isTightFamily_iff_hasCompactSublevelPotential _).2 hφ
  obtain ⟨ν, ψ, hψ, hlim⟩ := source_prokhorov_tight_exists_convergent_subseq μ hT
  refine ⟨ν, source_prokhorov_potential_unique_clusterPt_tendsto μ hφ ν fun ν' hν' => ?_⟩
  obtain ⟨ψ', hψ', hlim'⟩ := hν'.tendsto_subseq
  exact huniq ν' ν ψ' ψ hψ' hψ hlim' hlim

end Polish

end ProSto.Basics
