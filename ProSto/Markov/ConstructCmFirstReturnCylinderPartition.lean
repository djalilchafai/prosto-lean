import ProSto.Markov.WeakMarkovMeasureCylinderSlice

/-!
# Partition of a first-return fiber into finite history cylinders

Source: the first-return decomposition used for the strong Markov argument.
For each fixed time `t`, this module identifies `{T=t}` with the disjoint
union of the length-`t+1` cylinders whose finite history starts at `x`, hits
`x` at `t`, and avoids `x` at the intermediate positive times.

The equality is stated almost surely under the supplied first-return
specification. It is a set-level partition only: combining each history with
a finite suffix cylinder and summing the resulting masses is the next step.
-/

open MeasureTheory

namespace ProSto.Markov

/-- A finite path through time `t` that records a first positive return to
`x` exactly at `t`. -/
def FirstReturnPrefixHistory {E : Type*} (x : E) (t : ℕ)
    (a : Fin (t + 1) → E) : Prop :=
  0 < t ∧ a ⟨0, by omega⟩ = x ∧ a (Fin.last t) = x ∧
    ∀ i : Fin (t + 1), 0 < i.val → i.val < t → a i ≠ x

/-- The countable index type of finite first-return histories through time `t`.
-/
def FirstReturnPrefixSlice {E : Type*} (x : E) (t : ℕ) :=
  {a : Fin (t + 1) → E // FirstReturnPrefixHistory x t a}

/-- For a path law on which `T` is the first positive return to `x`, the
fiber `{T=t}` is the union of exactly the finite-history cylinders recording
that return. -/
theorem firstReturnFiber_ae_eq_historyCylinderUnion
    {E : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → E) (x : E)
    (T : Ω → Option ℕ)
    (hFirst : ∀ᵐ ω ∂μ, FirstReturnTimeAt X x T ω)
    (t : ℕ) :
    {ω | T ω = some t} =ᵐ[μ]
      ⋃ a : FirstReturnPrefixSlice x t,
        {ω | ∀ i : Fin (t + 1), X i.val ω = a.val i} := by
  filter_upwards [hFirst] with ω hω
  apply propext
  constructor
  · intro hT
    cases ht : T ω with
    | none => simp [ht] at hT
    | some s =>
      have hst : s = t := by simpa [ht] using hT
      subst s
      obtain ⟨hstart, hreturn⟩ := hω
      simp only [ht] at hreturn
      obtain ⟨htpos, hhit, hbefore⟩ := hreturn
      let a : Fin (t + 1) → E := fun i => X i.val ω
      have ha : FirstReturnPrefixHistory x t a := by
        refine ⟨htpos, hstart, ?_, ?_⟩
        · simpa [a] using hhit
        · intro i hi hit
          exact hbefore i.val hi hit
      refine Set.mem_iUnion.mpr ⟨⟨a, ha⟩, ?_⟩
      intro i
      rfl
  · intro hUnion
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hUnion
    have haProp := a.property
    have hPath : ∀ i : Fin (t + 1), X i.val ω = a.val i := by
      simpa using ha
    have hStart : X 0 ω = x := by
      have h := hPath ⟨0, by omega⟩
      exact h.trans (by simpa using haProp.2.1)
    have hHit : X t ω = x := by
      have h := hPath (Fin.last t)
      exact h.trans (by simpa using haProp.2.2.1)
    cases ht : T ω with
    | none =>
      obtain ⟨_hstart, hreturn⟩ := hω
      simp only [ht] at hreturn
      exact (hreturn t haProp.1 hHit).elim
    | some s =>
      obtain ⟨_hstart, hreturn⟩ := hω
      simp only [ht] at hreturn
      obtain ⟨hspos, hsHit, hsBefore⟩ := hreturn
      have hst : s = t := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hst | hts
        · have hsNot := haProp.2.2.2 ⟨s, by omega⟩ hspos hst
          exact hsNot ((hPath ⟨s, by omega⟩).symm.trans hsHit)
        · exact (hsBefore t haProp.1 hts hHit).elim
      simpa [ht, hst]

end ProSto.Markov
