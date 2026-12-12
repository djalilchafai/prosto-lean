import Mathlib

/-! Arbitrarily close value oscillation to the left of a time produces
arbitrarily many chronologically ordered genuine upcrossings. -/
open Set
open scoped NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_left_oscillation_crossing_witness (u : ℕ → ℝ≥0) (v : ℕ → ℝ)
    (A t : ℝ≥0) (hAt : A < t) (a b : ℝ)
    (hlo : ∀ c : ℝ≥0, A ≤ c → c < t → ∃ i, c < u i ∧ u i < t ∧ v i ≤ a)
    (hhi : ∀ c : ℝ≥0, A ≤ c → c < t → ∃ i, c < u i ∧ u i < t ∧ b ≤ v i) :
    ∀ m : ℕ, ∃ l r : ℕ → ℕ,
      (∀ j, j < m → A < u (l j) ∧ u (l j) < u (r j) ∧ u (r j) < t ∧ v (l j) ≤ a ∧ b ≤ v (r j)) ∧
      (∀ i j, i < j → j < m → u (r i) < u (l j)) := by
  intro m
  induction m with
  | zero => exact ⟨fun _ => 0,fun _ => 0,by omega,by omega⟩
  | succ m ih =>
    obtain ⟨l,r,hpair,horder⟩ := ih
    let c : ℝ≥0 := if hm : m = 0 then A else u (r (m-1))
    have hAc : A ≤ c := by
      dsimp [c]
      split_ifs with hm
      · exact le_rfl
      · have hh := hpair (m-1) (by omega)
        exact (hh.1.trans hh.2.1).le
    have hct : c < t := by
      dsimp [c]
      split_ifs with hm
      · exact hAt
      · exact (hpair (m-1) (by omega)).2.2.1
    have hcle (j : ℕ) (hj : j < m) : u (r j) ≤ c := by
      have hm : m ≠ 0 := by omega
      dsimp only [c]
      rw [dite_eq_right hm]
      by_cases hjlast : j = m-1
      · rw [hjlast]
      · exact ((horder j (m-1) (by omega) (by omega)).trans
          (hpair (m-1) (by omega)).2.1).le
    obtain ⟨l0,hcl,hlt,hvl⟩ := hlo c hAc hct
    obtain ⟨r0,hlr,hrt,hvr⟩ := hhi (u l0) (hAc.trans hcl.le) hlt
    refine ⟨(fun j => if j < m then l j else l0),(fun j => if j < m then r j else r0),?_,?_⟩
    · intro j hj
      by_cases hjm : j < m
      · simp only [ite_eq_left hjm]
        exact hpair j hjm
      · simp only [ite_eq_right hjm]
        exact ⟨hAc.trans_lt hcl,hlr,hrt,hvl,hvr⟩
    · intro i j hij hj
      by_cases hjm : j < m
      · have him : i < m := hij.trans hjm
        simp only [ite_eq_left him,ite_eq_left hjm]
        exact horder i j hij hjm
      · have him : i < m := by omega
        simp only [ite_eq_left him,ite_eq_right hjm]
        exact (hcle i him).trans_lt hcl

end ProSto.Basics
