import Mathlib

/-! Isolated D17 deterministic finite simple-walk reflection infrastructure. -/
open Set
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian.SimpleWalkReflection

abbrev Word (n : ℕ) := Fin n → Bool

def sign (b : Bool) : ℤ := if b then 1 else -1

def step {n : ℕ} (w : Word n) (i : ℕ) : ℤ :=
  if hi : i<n then sign (w ⟨i,hi⟩) else 0

def position {n : ℕ} (w : Word n) (k : ℕ) : ℤ := ∑ i ∈ Finset.range k, step w i

def reflectAt {n : ℕ} (w : Word n) (k : ℕ) : Word n :=
  fun i => if (i : ℕ)<k then w i else !(w i)

@[simp] theorem position_zero {n : ℕ} (w : Word n) : position w 0=0 := by simp [position]

theorem position_succ {n : ℕ} (w : Word n) (k : ℕ) :
    position w (k+1)=position w k+step w k := by simp [position,Finset.sum_range_succ]

theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> norm_num [sign]

theorem step_sign {n : ℕ} (w : Word n) (i : ℕ) (hi : i<n) :
    step w i = -1 ∨ step w i=1 := by
  simp only [step,dite_eq_left hi]
  cases w ⟨i,hi⟩ <;> simp [sign]

theorem reflectAt_involutive {n : ℕ} (w : Word n) (k : ℕ) : reflectAt (reflectAt w k) k=w := by
  funext i
  by_cases hi : (i : ℕ)<k <;> simp [reflectAt,hi]

theorem step_reflectAt_before {n : ℕ} (w : Word n) (k i : ℕ) (hi : i<k) :
    step (reflectAt w k) i=step w i := by
  by_cases hin : i<n <;> simp [step,reflectAt,hin,hi]

theorem step_reflectAt_after {n : ℕ} (w : Word n) (k i : ℕ) (hi : k ≤ i) :
    step (reflectAt w k) i= -step w i := by
  by_cases hin : i<n <;> simp [step,reflectAt,hin,not_lt.mpr hi,sign_not]

theorem position_reflectAt_before {n : ℕ} (w : Word n) (k j : ℕ) (hj : j ≤ k) :
    position (reflectAt w k) j=position w j := by
  apply Finset.sum_congr rfl
  intro i hi
  exact step_reflectAt_before w k i (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)

theorem position_add {n : ℕ} (w : Word n) (k m : ℕ) :
    position w (k+m)=position w k+∑ i ∈ Finset.range m, step w (k+i) := by
  exact Finset.sum_range_add (fun i => step w i) k m

theorem position_reflectAt_after {n : ℕ} (w : Word n) (k j : ℕ) (hj : k ≤ j) :
    position (reflectAt w k) j=2*position w k-position w j := by
  have hw := position_add w k (j-k)
  have hr := position_add (reflectAt w k) k (j-k)
  rw [Nat.add_sub_of_le hj] at hw hr
  have ht : (∑ i ∈ Finset.range (j-k), step (reflectAt w k) (k+i))=
      -(∑ i ∈ Finset.range (j-k), step w (k+i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact step_reflectAt_after w k (k+i) (Nat.le_add_right k i)
  rw [hr,position_reflectAt_before w k k le_rfl,ht,hw]
  ring

theorem reflectAt_after_word {n : ℕ} (w : Word n) (k : ℕ) (hk : n ≤ k) : reflectAt w k=w := by
  funext i
  simp only [reflectAt,ite_eq_left (lt_of_lt_of_le i.isLt hk)]

/-- Integer skip-free paths cannot cross a nonnegative integer level without
hitting it. This is derived from the actual ±1 increments. -/
theorem hit_of_terminal_ge {n : ℕ} (w : Word n) (a : ℤ) (ha : 0 ≤ a)
    (m : ℕ) (hm : m ≤ n) (hval : a ≤ position w m) :
    ∃ k ≤ m, position w k=a := by
  induction m with
  | zero => exact ⟨0,le_rfl,by simpa using (le_antisymm (by simpa using hval) ha).symm⟩
  | succ m ih =>
    by_cases hprev : a ≤ position w m
    · obtain ⟨k,hk,he⟩ := ih (Nat.le_of_succ_le hm) hprev
      exact ⟨k,hk.trans (Nat.le_succ m),he⟩
    · have hs : step w m ≤ 1 := by
        rcases step_sign w m (lt_of_lt_of_le (Nat.lt_succ_self m) hm) with hs | hs <;> omega
      have he : position w (m+1)=a := by
        rw [position_succ] at hval ⊢
        omega
      exact ⟨m+1,le_rfl,he⟩
end ProSto.Brownian.SimpleWalkReflection
