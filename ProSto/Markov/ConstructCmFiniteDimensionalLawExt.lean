import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Extension from finite-dimensional laws to the full path law

Source: `ch-markov.tex:634–649`, where the finite-state cylinder identity is
first proved and then used to identify the law of the shifted chain. This
module isolates the π-system/measure-uniqueness step on `E^ℕ`: equality of all
finite-coordinate marginals implies equality of path measures.

The input is equality of the finite-dimensional pushforward measures, not a
Markov or strong Markov property. Connecting the random first-return suffix
cylinder formula to every finite-coordinate marginal remains a separate
finite-index reindexing step.
-/

open MeasureTheory

namespace ProSto.Markov

/-- If two finite measures on a countable product have the same law on every
finite set of coordinates, then they are equal on the product σ-algebra.
This is the π-system extension step from finite-dimensional cylinder laws to
the full Borel/path law. -/
theorem pathMeasure_eq_of_all_finiteCoordinate_marginals
    {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)]
    (μ ν : Measure (∀ n, E n))
    (hμFinite : μ Set.univ ≠ ⊤)
    (hMarginal : ∀ s : Finset ℕ,
      (μ.map (Finset.restrict s)) = (ν.map (Finset.restrict s))) :
    μ = ν := by
  classical
  let C := MeasureTheory.measurableCylinders E
  have hGen : (inferInstance : MeasurableSpace (∀ n, E n)) =
      MeasurableSpace.generateFrom C := by
    exact MeasureTheory.generateFrom_measurableCylinders.symm
  have hPi : IsPiSystem C := MeasureTheory.isPiSystem_measurableCylinders
  have hCover : (⋃₀ ({Set.univ} : Set (Set (∀ n, E n)))) = Set.univ := by
    ext x
    simp
  have hCylEq : ∀ s ∈ C, μ s = ν s := by
    intro s hs
    obtain ⟨t, A, hA, rfl⟩ :=
      (MeasureTheory.mem_measurableCylinders s).mp hs
    have hMap := hMarginal t
    have hMapApply := congrArg (fun ρ : Measure (∀ i : t, E i) => ρ A) hMap
    have hf : Measurable (Finset.restrict t : (∀ n, E n) → ∀ i : t, E i) :=
      measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
    calc
      μ (MeasureTheory.cylinder t A) = (μ.map (Finset.restrict t)) A := by
        rw [Measure.map_apply hf hA]
        rfl
      _ = (ν.map (Finset.restrict t)) A := hMapApply
      _ = ν (MeasureTheory.cylinder t A) := by
        rw [Measure.map_apply hf hA]
        rfl
  have hUnivC : Set.univ ∈ C :=
    MeasureTheory.univ_mem_measurableCylinders E
  have hTopC : ∀ t ∈ ({Set.univ} : Set (Set (∀ n, E n))), μ t ≠ ⊤ := by
    intro t ht
    simpa [Set.mem_singleton_iff.mp ht] using hμFinite
  exact MeasureTheory.Measure.ext_of_generateFrom_of_cover_subset
    hGen hPi (by
      intro t ht
      rw [Set.mem_singleton_iff.mp ht]
      exact hUnivC)
    (Set.countable_singleton _) hCover hTopC hCylEq

end ProSto.Markov
