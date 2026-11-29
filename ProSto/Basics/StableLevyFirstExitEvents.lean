import ProSto.Basics.StableLevyPartialSumFiltration

/-! Actual first-exit events partition the finite-grid maximum event and
force a terminal exceedance unless the future displacement is large. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyFirstExitEvent_disjoint {Ω : Type*} (X : ℕ → Ω → ℝ) (R : ℝ) :
    Pairwise (fun i j => Disjoint (stableLevyFirstExitEvent X R i) (stableLevyFirstExitEvent X R j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro ω hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (hj.2 i h)) hi.1
  · exact (not_lt_of_ge (hi.2 j h)) hj.1

theorem stableLevyFirstExitEvent_union {Ω : Type*} (X : ℕ → Ω → ℝ) (R : ℝ) (N : ℕ) :
    (⋃ j : Fin (N+1), stableLevyFirstExitEvent X R j.val) =
      {ω | ∃ j, j ≤ N ∧ R < |stableLevyPartialSum X j ω|} := by
  ext ω
  constructor
  · intro h
    rcases mem_iUnion.mp h with ⟨j,hj⟩
    exact ⟨j.val,Nat.le_of_lt_succ j.isLt,hj.1⟩
  · rintro ⟨j,hj,hval⟩
    have hex : ∃ i, R < |stableLevyPartialSum X i ω| := ⟨j,hval⟩
    let i := Nat.find hex
    have hile : i ≤ j := Nat.find_min' hex hval
    have himin : ∀ l, l < i → |stableLevyPartialSum X l ω| ≤ R := by
      intro l hl
      exact not_lt.mp (Nat.find_min hex hl)
    exact mem_iUnion.mpr ⟨⟨i,Nat.lt_succ_iff.mpr (hile.trans hj)⟩,Nat.find_spec hex,himin⟩

theorem stableLevyFirstExitEvent_terminal_or_future {Ω : Type*} (X : ℕ → Ω → ℝ)
    (A R : ℝ) (N j : ℕ) (hj : j ≤ N) :
    stableLevyFirstExitEvent X (A+R) j ⊆
      {ω | A < |stableLevyPartialSum X N ω|} ∪
      {ω | R < |∑ i ∈ Finset.Ico j N, X i ω|} := by
  intro ω hω
  by_cases hfuture : R < |∑ i ∈ Finset.Ico j N, X i ω|
  · exact Or.inr hfuture
  · apply Or.inl
    change A < |stableLevyPartialSum X N ω|
    have hdecomp : stableLevyPartialSum X N ω =
        stableLevyPartialSum X j ω+(∑ i ∈ Finset.Ico j N, X i ω) := by
      rw [Finset.sum_Ico_eq_sub _ hj]
      unfold stableLevyPartialSum
      ring
    have hnorm : |stableLevyPartialSum X j ω| ≤ |stableLevyPartialSum X N ω|+
        |∑ i ∈ Finset.Ico j N, X i ω| := by
      have he : stableLevyPartialSum X j ω = stableLevyPartialSum X N ω-
          (∑ i ∈ Finset.Ico j N, X i ω) := by linarith [hdecomp]
      rw [he]
      simpa only [Real.norm_eq_abs] using norm_sub_le (stableLevyPartialSum X N ω)
        (∑ i ∈ Finset.Ico j N, X i ω)
    have hx : A+R < |stableLevyPartialSum X j ω| := hω.1
    have hf : |∑ i ∈ Finset.Ico j N, X i ω| ≤ R := not_lt.mp hfuture
    have ht : A+R < |stableLevyPartialSum X N ω|+R :=
      hx.trans_le (hnorm.trans (add_le_add le_rfl hf))
    exact lt_of_add_lt_add_right ht

end ProSto.Basics
