import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic

/-! Actual embedded state-change indices U_n in the printed `carac-L`
proof. They count genuine adjacent state changes and preserve infinity when
there are no further changes; no jump-time or jump-chain law is assumed. -/
open Set Classical
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson

def sourceCtmcChangeCount {E : Type*} (z : ℕ  →  E) (m : ℕ) : ℕ := by
  classical
  exact ((Finset.range m).filter (fun j => z (j+1)  ≠  z j)).card

@[simp] theorem sourceCtmcChangeCount_zero {E : Type*} (z : ℕ  →  E) : sourceCtmcChangeCount z 0=0 := by
  simp [sourceCtmcChangeCount]

theorem sourceCtmcChangeCount_succ {E : Type*} (z : ℕ  →  E) (m : ℕ) :
    sourceCtmcChangeCount z (m+1)=sourceCtmcChangeCount z m+if z (m+1)  ≠  z m then 1 else 0 := by
  classical
  by_cases h : z (m+1)=z m <;>
    simp [sourceCtmcChangeCount,Finset.range_add_one,Finset.filter_insert,h,Finset.mem_filter]

theorem sourceCtmcChangeCount_monotone {E : Type*} (z : ℕ  →  E) : Monotone (sourceCtmcChangeCount z) := by
  classical
  intro m n hmn
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))

theorem sourceCtmcChangeCount_le {E : Type*} (z : ℕ  →  E) (m : ℕ) : sourceCtmcChangeCount z m  ≤  m := by
  classical
  simpa only [sourceCtmcChangeCount,Finset.card_range] using Finset.card_le_card (Finset.filter_subset
    (fun j => z (j+1)  ≠  z j) (Finset.range m))

theorem sourceCtmcChangeCount_add {E : Type*} (z : ℕ  →  E) (m n : ℕ) :
    sourceCtmcChangeCount z (m+n)=sourceCtmcChangeCount z m+
      sourceCtmcChangeCount (fun j => z (m+j)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ,sourceCtmcChangeCount_succ,ih,sourceCtmcChangeCount_succ]
    simp only [Nat.add_assoc]

theorem sourceCtmcChangeCount_zero_iff {E : Type*} (z : ℕ  →  E) (m : ℕ) :
    sourceCtmcChangeCount z m=0  ↔  ∀ j,j < m  →  z (j+1)=z j := by
  classical
  unfold sourceCtmcChangeCount
  rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  simp

theorem sourceCtmc_state_constant_of_zero_changes {E : Type*} (z : ℕ  →  E) (m : ℕ)
    (h : sourceCtmcChangeCount z m=0) : ∀ j,j ≤ m  →  z j=z 0 := by
  have hz := (sourceCtmcChangeCount_zero_iff z m).mp h
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih => exact (hz j (by omega)).trans (ih (by omega))

def sourceCtmcEmbeddedIndex {E : Type*} (z : ℕ  →  E) (n : ℕ) : WithTop ℕ := by
  classical
  exact if h : ∃ m,n ≤ sourceCtmcChangeCount z m then (Nat.find h : ℕ) else ⊤

@[simp] theorem sourceCtmcEmbeddedIndex_zero {E : Type*} (z : ℕ  →  E) :
    sourceCtmcEmbeddedIndex z 0=0 := by
  classical
  simp [sourceCtmcEmbeddedIndex]

theorem sourceCtmcEmbeddedIndex_le_iff {E : Type*} (z : ℕ  →  E) (n m : ℕ) :
    sourceCtmcEmbeddedIndex z n  ≤  (m : WithTop ℕ)  ↔  n ≤ sourceCtmcChangeCount z m := by
  classical
  unfold sourceCtmcEmbeddedIndex
  split_ifs with h
  · change (Nat.find h : WithTop ℕ)  ≤  (m : WithTop ℕ)  ↔  _
    constructor
    · intro hm
      exact (Nat.find_spec h).trans (sourceCtmcChangeCount_monotone z (WithTop.coe_le_coe.mp hm))
    · exact fun hm => WithTop.coe_le_coe.mpr (Nat.find_min' h hm)
  · have hm : ¬n ≤ sourceCtmcChangeCount z m := fun hm => h ⟨m,hm⟩
    simp [hm]

theorem sourceCtmcEmbeddedIndex_spec {E : Type*} (z : ℕ  →  E) (n m : ℕ)
    (h : sourceCtmcEmbeddedIndex z n=(m : WithTop ℕ)) :
    n ≤ sourceCtmcChangeCount z m  ∧  ∀ j,j < m  →  sourceCtmcChangeCount z j < n := by
  classical
  unfold sourceCtmcEmbeddedIndex at h
  split_ifs at h with hex
  · have he : Nat.find hex=m := WithTop.coe_injective h
    subst m
    exact ⟨Nat.find_spec hex,fun j hj => lt_of_not_ge (Nat.find_min hex hj)⟩
  · simp at h

theorem sourceCtmcEmbeddedIndex_count {E : Type*} (z : ℕ  →  E) (n m : ℕ)
    (h : sourceCtmcEmbeddedIndex z n=(m : WithTop ℕ)) : sourceCtmcChangeCount z m=n := by
  have hs := sourceCtmcEmbeddedIndex_spec z n m h
  cases m with
  | zero => rw [sourceCtmcChangeCount_zero] at hs ⊢; omega
  | succ m =>
    have hp := hs.2 m (by omega)
    rw [sourceCtmcChangeCount_succ] at hs ⊢
    split_ifs at hs ⊢ <;> omega

theorem sourceCtmcEmbeddedIndex_lower {E : Type*} (z : ℕ  →  E) (n : ℕ) :
    (n : WithTop ℕ) ≤ sourceCtmcEmbeddedIndex z n := by
  cases h : sourceCtmcEmbeddedIndex z n with
  | top => exact le_top
  | coe m =>
    exact WithTop.coe_le_coe.mpr ((sourceCtmcEmbeddedIndex_spec z n m h).1.trans (sourceCtmcChangeCount_le z m))

theorem sourceCtmcEmbeddedIndex_monotone {E : Type*} (z : ℕ  →  E) : Monotone (sourceCtmcEmbeddedIndex z) := by
  intro i j hij
  cases hj : sourceCtmcEmbeddedIndex z j with
  | top => exact le_top
  | coe m =>
    apply (sourceCtmcEmbeddedIndex_le_iff z i m).mpr
    exact hij.trans (sourceCtmcEmbeddedIndex_spec z j m hj).1

end ProSto.Poisson
