import ProSto.Conditioning.DiscretePartitionSourceIdentification

/-! Exact raw event algebra of a countable disjoint family, source
ch-conditionnement.tex205–229. Option.none denotes the ONE residual atom;
its subsets are not silently adjoined, even when that atom is null. -/
open MeasureTheory Set
namespace ProSto.Conditioning

def discreteCompletedAtom {Ω : Type*} (B : ℕ → Set Ω) : Option ℕ → Set Ω
  | none => (⋃ n, B n)ᶜ
  | some n => B n

theorem discreteCompletedAtom_fiber {Ω : Type*} (B : ℕ → Set Ω)
    (hD : Pairwise fun i j => Disjoint (B i) (B j)) (i : Option ℕ) :
    discreteCompletedAtom B i = discreteAtomIndex B ⁻¹' {i} := by
  ext ω
  cases i with
  | none => exact (discreteAtomIndex_eq_none_iff B ω).symm
  | some n => exact (discreteAtomIndex_eq_some_iff B hD ω n).symm

theorem discreteCompletedAtom_cover {Ω : Type*} (B : ℕ → Set Ω) :
    (⋃ i : Option ℕ, discreteCompletedAtom B i) = Set.univ := by
  ext ω
  simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
  by_cases h : ω ∈ ⋃ n, B n
  · obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
    exact ⟨some n,hn⟩
  · exact ⟨none,h⟩

theorem discreteCompletedAtom_pairwise {Ω : Type*} (B : ℕ → Set Ω)
    (hD : Pairwise fun i j => Disjoint (B i) (B j)) :
    Pairwise fun i j : Option ℕ => Disjoint (discreteCompletedAtom B i) (discreteCompletedAtom B j) := by
  intro i j hij
  rw [discreteCompletedAtom_fiber B hD i,discreteCompletedAtom_fiber B hD j]
  apply Set.disjoint_left.mpr
  intro ω hi hj
  exact hij (hi.symm.trans hj)

/-- Literal source raw event identity. No probability, AE cover, ambient
measurability or completion contract is needed for this set-theoretic theorem. -/
theorem discrete_generated_event_iff_completed_union {Ω : Type*}
    (B : ℕ → Set Ω) (hD : Pairwise fun i j => Disjoint (B i) (B j)) (A : Set Ω) :
    MeasurableSet[MeasurableSpace.generateFrom (Set.range B)] A ↔
      ∃ I : Set (Option ℕ), A = ⋃ i ∈ I, discreteCompletedAtom B i := by
  rw [← partitionSigma_discreteAtomIndex_eq_generateFrom B hD]
  constructor
  · intro hA
    obtain ⟨I,_,hI⟩ := MeasurableSpace.measurableSet_comap.mp hA
    refine ⟨I,?_⟩
    rw [← hI]
    ext ω
    simp only [discreteCompletedAtom_fiber B hD,Set.mem_preimage,Set.mem_iUnion,Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨discreteAtomIndex B ω,h,rfl⟩
    · rintro ⟨i,hi,he⟩
      exact he.symm ▸ hi
  · rintro ⟨I,rfl⟩
    have he : (⋃ i ∈ I, discreteCompletedAtom B i) = discreteAtomIndex B ⁻¹' I := by
      ext ω
      simp only [discreteCompletedAtom_fiber B hD,Set.mem_iUnion,Set.mem_preimage,Set.mem_singleton_iff]
      constructor
      · rintro ⟨i,hi,he⟩
        exact he.symm ▸ hi
      · intro h
        exact ⟨discreteAtomIndex B ω,h,rfl⟩
    rw [he]
    exact MeasurableSpace.measurableSet_comap.mpr ⟨I,trivial,rfl⟩

end ProSto.Conditioning
