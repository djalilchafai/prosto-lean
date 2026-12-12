import Mathlib

/-! Arbitrarily close two-sided value oscillation to the right of a time
produces arbitrarily many genuine chronologically ordered upcrossings.
This is a deterministic prerequisite for dense-time regularization. -/
open Set
open scoped NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_right_oscillation_crossing_witness (u : ℕ → ℝ≥0) (v : ℕ → ℝ)
    (t B : ℝ≥0) (htB : t < B) (a b : ℝ)
    (hlo : ∀ c : ℝ≥0, t < c → c ≤ B → ∃ i, t < u i ∧ u i < c ∧ v i ≤ a)
    (hhi : ∀ c : ℝ≥0, t < c → c ≤ B → ∃ i, t < u i ∧ u i < c ∧ b ≤ v i) :
    ∀ m : ℕ, ∃ l r : ℕ → ℕ,
      (∀ j, j < m → t < u (l j) ∧ u (l j) < u (r j) ∧ u (r j) < B ∧ v (l j) ≤ a ∧ b ≤ v (r j)) ∧
      (∀ i j, i < j → j < m → u (r i) < u (l j)) := by
  intro m
  induction m with
  | zero => exact ⟨fun _ => 0,fun _ => 0,by omega,by omega⟩
  | succ m ih =>
    obtain ⟨l,r,hpair,horder⟩ := ih
    let c : ℝ≥0 := if hm : m = 0 then B else u (l 0)
    have htc : t < c := by
      dsimp [c]
      split_ifs with hm
      · exact htB
      · exact (hpair 0 (Nat.pos_of_ne_zero hm)).1
    have hcB : c ≤ B := by
      dsimp [c]
      split_ifs with hm
      · exact le_rfl
      · have hh := hpair 0 (Nat.pos_of_ne_zero hm)
        exact (hh.2.1.trans hh.2.2.1).le
    have hcle (j : ℕ) (hj : j < m) : c ≤ u (l j) := by
      have hm : m ≠ 0 := by omega
      dsimp only [c]
      rw [dite_eq_right hm]
      by_cases hj0 : j = 0
      · subst j
        exact le_rfl
      · exact ((hpair 0 (Nat.pos_of_ne_zero hm)).2.1.trans
          (horder 0 j (Nat.pos_of_ne_zero hj0) hj)).le
    obtain ⟨r0,htr,hrc,hvr⟩ := hhi c htc hcB
    obtain ⟨l0,htl,hlr,hvl⟩ := hlo (u r0) htr (hrc.le.trans hcB)
    refine ⟨(fun | 0 => l0 | j+1 => l j),(fun | 0 => r0 | j+1 => r j),?_,?_⟩
    · intro j hj
      cases j with
      | zero => exact ⟨htl,hlr,hrc.trans_le hcB,hvl,hvr⟩
      | succ j => exact hpair j (Nat.lt_of_succ_lt_succ hj)
    · intro i j hij hj
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j => exact hrc.trans_le (hcle j (Nat.lt_of_succ_lt_succ hj))
      | succ i =>
        cases j with
        | zero => omega
        | succ j => exact horder i j (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)

end ProSto.Basics
