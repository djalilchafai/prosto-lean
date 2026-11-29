import ProSto.Markov.ConstructCmFiniteDimensionalLawExt
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# From prefix atoms to arbitrary finite-coordinate marginals

This is the reindexing step needed after the random-return prefix-cylinder
identity. A cylinder specifying coordinates in a finite set `s` is partitioned
by the complete prefix through a bound `n`; summing the disjoint prefix atoms
gives the finite-coordinate marginal. The source proof of `prop-mark`
(`ch-markov.tex:634–649`) sums time atoms and finite state cylinders, but does
not spell out this intermediate reindexing or the subsequent measure-uniqueness
argument.

The prefix-atom identity is an explicit input: this module does not identify
the random shift with the source's shifted path law.
-/

open MeasureTheory

namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- Paths whose first `n+1` coordinates are exactly `q`. -/
def constructCmPrefixAtom (n : ℕ) (q : Fin (n + 1) → E) : Set (ℕ → E) :=
  {ω | ∀ j, ω j.val = q j}

def constructCmPrefixProjection (n : ℕ) (ω : ℕ → E) : Fin (n + 1) → E :=
  fun j => ω j.val

/-- A cylinder specifying the coordinates in a finite index set. -/
def constructCmFiniteCoordinateAtom (s : Finset ℕ)
    (a : ∀ i : s, E) : Set (ℕ → E) :=
  {ω | ∀ i : s, ω i.val = a i}

/-- Prefix assignments compatible with the specified finite-coordinate
assignment. -/
def constructCmCompatiblePrefix (s : Finset ℕ) (n : ℕ)
    (hbound : ∀ i : s, i.val ≤ n) (a : ∀ i : s, E) :=
  {q : Fin (n + 1) → E // ∀ i : s,
    q ⟨i.val, Nat.lt_succ_of_le (hbound i)⟩ = a i}

/-- The finite-coordinate atom is the disjoint union of the contiguous prefix
atoms whose assignments agree with it. -/
theorem constructCmFiniteCoordinateAtom_eq_iUnion_prefix
    (s : Finset ℕ) (n : ℕ)
    (hbound : ∀ i : s, i.val ≤ n) (a : ∀ i : s, E) :
    constructCmFiniteCoordinateAtom s a =
      ⋃ q : constructCmCompatiblePrefix s n hbound a,
        constructCmPrefixAtom n q.val := by
  classical
  ext ω
  constructor
  · intro hω
    let q : Fin (n + 1) → E := fun j => ω j.val
    have hq : ∀ i : s,
        q ⟨i.val, Nat.lt_succ_of_le (hbound i)⟩ = a i := by
      intro i
      exact hω i
    refine Set.mem_iUnion.mpr ⟨⟨q, hq⟩, ?_⟩
    intro j
    rfl
  · intro hω
    rcases Set.mem_iUnion.mp hω with ⟨q, hq⟩
    intro i
    calc
      ω i.val = q.val ⟨i.val, Nat.lt_succ_of_le (hbound i)⟩ :=
        hq ⟨i.val, Nat.lt_succ_of_le (hbound i)⟩
      _ = a i := q.property i

/-- Distinct compatible prefix atoms in this partition are disjoint. -/
theorem pairwiseDisjoint_constructCmCompatiblePrefix
    (s : Finset ℕ) (n : ℕ)
    (hbound : ∀ i : s, i.val ≤ n) (a : ∀ i : s, E) :
    Pairwise (Function.onFun Disjoint
      (fun q : constructCmCompatiblePrefix s n hbound a =>
        constructCmPrefixAtom n q.val)) := by
  classical
  intro q r hqr
  change Disjoint (constructCmPrefixAtom n q.val)
    (constructCmPrefixAtom n r.val)
  rw [Set.disjoint_left]
  intro ω hq hr
  apply hqr
  apply Subtype.ext
  funext j
  exact (hq j).symm.trans (hr j)

/-- Equality of all contiguous prefix atom masses implies equality of the
pushforward laws on every finite set of coordinates. This is the required
prefix-to-Finset reindexing/summation bridge. -/
theorem map_finiteCoordinates_eq_of_prefixAtom_eq
    (μ ν : Measure (ℕ → E)) (s : Finset ℕ)
    (hPrefix : ∀ n (q : Fin (n + 1) → E),
      μ (constructCmPrefixAtom n q) = ν (constructCmPrefixAtom n q)) :
    (μ.map (Finset.restrict s)) = (ν.map (Finset.restrict s) : Measure (∀ i : s, E) ) := by
  classical
  let n := s.sup id
  have hbound (i : s) : i.val ≤ n := Finset.le_sup (f := id) i.property
  have hMapMeas : Measurable (Finset.restrict s : (ℕ → E) → ∀ i : s, E) :=
    measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  letI : Countable (∀ i : s, E) := inferInstance
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply hMapMeas (measurableSet_singleton a),
    Measure.map_apply hMapMeas (measurableSet_singleton a)]
  have hCoordinateSet : constructCmFiniteCoordinateAtom s a =
      (Finset.restrict s) ⁻¹' ({a} : Set (∀ i : s, E)) := by
    ext ω
    change (∀ i : s, ω i.val = a i) ↔ Finset.restrict s ω = a
    constructor
    · intro h
      funext i
      exact h i
    · intro h i
      exact congrFun h i
  letI : Countable (Fin (n + 1) → E) := inferInstance
  have hPrefixMeas (q : constructCmCompatiblePrefix s n hbound a) :
      MeasurableSet (constructCmPrefixAtom n q.val) := by
    have hSet : constructCmPrefixAtom n q.val =
        constructCmPrefixProjection n ⁻¹' {q.val} := by
      ext ω
      simp only [constructCmPrefixAtom, constructCmPrefixProjection,
        Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        funext j
        exact h j
      · intro h j
        exact congrFun h j
    rw [hSet]
    exact MeasurableSet.preimage (measurableSet_singleton q.val)
      (measurable_pi_iff.mpr (fun _ => measurable_pi_apply _))
  letI : Countable (constructCmCompatiblePrefix s n hbound a) :=
    by unfold constructCmCompatiblePrefix; infer_instance
  have hμUnion := measure_iUnion (μ := μ)
    (pairwiseDisjoint_constructCmCompatiblePrefix s n hbound a)
    hPrefixMeas
  have hνUnion := measure_iUnion (μ := ν)
    (pairwiseDisjoint_constructCmCompatiblePrefix s n hbound a)
    hPrefixMeas
  rw [← constructCmFiniteCoordinateAtom_eq_iUnion_prefix s n hbound a] at hμUnion hνUnion
  calc
    μ (Finset.restrict s ⁻¹' ({a} : Set (∀ i : s, E))) =
        μ (constructCmFiniteCoordinateAtom s a) := by rw [hCoordinateSet]
    _ =
        ∑' q : constructCmCompatiblePrefix s n hbound a,
          μ (constructCmPrefixAtom n q.val) := hμUnion
    _ = ∑' q : constructCmCompatiblePrefix s n hbound a,
          ν (constructCmPrefixAtom n q.val) := by
      apply tsum_congr
      intro q
      exact hPrefix n q.val
    _ = ν (constructCmFiniteCoordinateAtom s a) := hνUnion.symm
    _ = ν (Finset.restrict s ⁻¹' ({a} : Set (∀ i : s, E))) := by
      rw [hCoordinateSet]

end ProSto.Markov
