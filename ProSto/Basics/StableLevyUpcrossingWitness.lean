import ProSto.Basics.StableLevyUpcrossingNaturality

/-! A genuine alternating crossing witness is counted by the greedy
upcrossing statistic. This deterministic bridge permits finite-grid
refinement arguments without assuming path limits. -/
open MeasureTheory Set Filter
noncomputable section
namespace ProSto.Basics

theorem stableLevy_upcrossing_witness_le_count {Ω : Type*} (f : ℕ → Ω → ℝ)
    (ω : Ω) (a b : ℝ) (hab : a < b) (N m : ℕ) (l r : ℕ → ℕ)
    (hlr : ∀ j, j < m → l j ≤ r j) (hrN : ∀ j, j < m → r j < N)
    (horder : ∀ j, j+1 < m → r j ≤ l (j+1))
    (hlow : ∀ j, j < m → f (l j) ω ≤ a)
    (hhigh : ∀ j, j < m → b ≤ f (r j) ω) :
    m ≤ upcrossingsBefore a b f N ω := by
  have hstep (j : ℕ) (hj : j < m)
      (hp : upperCrossingTime a b f N j ω ≤ l j) :
      upperCrossingTime a b f N (j+1) ω ≤ r j := by
    have hlowhit : lowerCrossingTimeAux a f (upperCrossingTime a b f N j ω) N ω ≤ l j := by
      exact hittingBtwn_le_of_mem hp ((hlr j hj).trans (hrN j hj).le) (hlow j hj)
    rw [upperCrossingTime_succ]
    exact hittingBtwn_le_of_mem (hlowhit.trans (hlr j hj)) (hrN j hj).le (hhigh j hj)
  have hg : ∀ j, j < m → upperCrossingTime a b f N (j+1) ω ≤ r j := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact hstep 0 hj (by simp only [upperCrossingTime_zero,Pi.bot_apply];exact Nat.zero_le _)
    | succ j ih =>
      intro hj
      exact hstep (j+1) hj ((ih (Nat.lt_of_succ_lt hj)).trans (horder j hj))
  by_cases hm : m = 0
  · subst m
    exact Nat.zero_le _
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hlt : upperCrossingTime a b f N (j+1) ω < N :=
      (hg j (Nat.lt_succ_self j)).trans_lt (hrN j (Nat.lt_succ_self j))
    exact le_csSup (upperCrossingTime_lt_bddAbove hab) hlt

end ProSto.Basics
