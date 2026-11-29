import Mathlib

/-!
# Enumerating a nonempty set of natural return times

Source context: `ch-markov.tex`, proof of `periode` (iii), where the positive
return times are listed increasingly. For an arbitrary nonempty set of
naturals, this file gives a surjective sequence by decoding natural codes in
the subtype and using one fixed member as the default when a code does not
decode. This single construction handles finite and infinite sets uniformly.
Non-vacuity of the return-time set for an irreducible chain is not proved here.
-/

namespace ProSto.Markov

/-- Enumerate the elements of a nonempty set through the `Encodable` subtype;
invalid codes are sent to the chosen default element. -/
noncomputable def enumerateNonemptyNatSet (S : Set ℕ) (hS : S.Nonempty) : ℕ → ℕ := by
  classical
  let default : {x : ℕ // x ∈ S} := ⟨Classical.choose hS, Classical.choose_spec hS⟩
  exact fun n => ((Encodable.decode n).getD default).val

theorem enumerateNonemptyNatSet_mem (S : Set ℕ) (hS : S.Nonempty) (n : ℕ) :
    enumerateNonemptyNatSet S hS n ∈ S := by
  classical
  let default : {x : ℕ // x ∈ S} := ⟨Classical.choose hS, Classical.choose_spec hS⟩
  exact ((Encodable.decode n).getD default).property

theorem enumerateNonemptyNatSet_surjective (S : Set ℕ) (hS : S.Nonempty)
    {x : ℕ} (hx : x ∈ S) : ∃ n, enumerateNonemptyNatSet S hS n = x := by
  classical
  refine ⟨Encodable.encode (⟨x, hx⟩ : {y : ℕ // y ∈ S}), ?_⟩
  simp [enumerateNonemptyNatSet]

/-- If the set consists of positive integers, the default-filled enumeration
is positive at every index as well as surjective onto the set. -/
theorem exists_positive_surjective_enumeration
    (S : Set ℕ) (hS : S.Nonempty)
    (hpositive : ∀ n, n ∈ S → 0 < n) :
    ∃ times : ℕ → ℕ,
      (∀ i, times i ∈ S) ∧
      (∀ x, x ∈ S → ∃ i, times i = x) ∧
      (∀ i, 0 < times i) := by
  refine ⟨enumerateNonemptyNatSet S hS, ?_, ?_, ?_⟩
  · intro i
    exact enumerateNonemptyNatSet_mem S hS i
  · intro x hx
    exact enumerateNonemptyNatSet_surjective S hS hx
  · intro i
    exact hpositive _ (enumerateNonemptyNatSet_mem S hS i)

end ProSto.Markov
