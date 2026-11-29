import ProSto.Martingales.ContinuousLocalCommonFiniteGrid

/-! Actual containing coarse blocks for common-refinement indices. These
finite statements supply physical-distance control for the arbitrary-mesh
oscillation estimate; no parent-cell contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
namespace ProSto.Martingales
noncomputable section

lemma continuousLocal_finite_blocks_cover (p : ℕ → ℕ) (N i : ℕ)
    (h0 : p 0 ≤ i) (hi : i<p N) : ∃ j<N, p j ≤ i ∧ i<p (j+1) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases hn : i<p N
    · obtain ⟨j,hj,hji⟩ := ih hn
      exact ⟨j,by omega,hji⟩
    · exact ⟨N,by omega,by omega,hi⟩

lemma continuousLocal_finiteGridRank_zero (s : Finset ℝ≥0) (h0 : (0 : ℝ≥0) ∈ s) :
    continuousLocal_finiteGridRank s 0 h0=0 := by
  have hp : 0<s.card := Finset.card_pos.mpr ⟨0,h0⟩
  have hh : (⟨0,h0⟩ : s) ≤ s.orderIsoOfFin rfl ⟨0,hp⟩ := by
    change (0 : ℝ≥0) ≤ _
    exact bot_le
  have he := (s.orderIsoOfFin rfl).symm.monotone hh
  rw [OrderIso.symm_apply_apply] at he
  exact Nat.eq_zero_of_le_zero he

lemma continuousLocal_commonGridLeftRank_zero (a b : ℕ → ℝ≥0) (N L : ℕ)
    (ha0 : a 0=0) : continuousLocal_commonGridLeftRank a b N L 0=0 := by
  have hmem := continuousLocal_commonGridSet_left a b N L 0 (Nat.zero_le N)
  rw [ha0] at hmem
  simpa only [continuousLocal_commonGridLeftRank,zero_min,ha0] using
    continuousLocal_finiteGridRank_zero (continuousLocal_commonGridSet a b N L) hmem

lemma continuousLocal_commonGridRightRank_zero (a b : ℕ → ℝ≥0) (N L : ℕ)
    (hb0 : b 0=0) : continuousLocal_commonGridRightRank a b N L 0=0 := by
  have hmem := continuousLocal_commonGridSet_right a b N L 0 (Nat.zero_le L)
  rw [hb0] at hmem
  simpa only [continuousLocal_commonGridRightRank,zero_min,hb0] using
    continuousLocal_finiteGridRank_zero (continuousLocal_commonGridSet a b N L) hmem

lemma continuousLocal_commonGrid_left_cell (a b : ℕ → ℝ≥0) (N L i : ℕ)
    (ha0 : a 0=0) (hi : i<continuousLocal_commonGridLeftRank a b N L N) :
    ∃ j<N, continuousLocal_commonGridLeftRank a b N L j ≤ i ∧
      i<continuousLocal_commonGridLeftRank a b N L (j+1) ∧
      a j ≤ continuousLocal_commonFiniteGrid a b N L i ∧
      continuousLocal_commonFiniteGrid a b N L i ≤ a (j+1) := by
  obtain ⟨j,hj,hji⟩ := continuousLocal_finite_blocks_cover
    (continuousLocal_commonGridLeftRank a b N L) N i
    (by rw [continuousLocal_commonGridLeftRank_zero a b N L ha0];exact Nat.zero_le i) hi
  have hm := continuousLocal_commonFiniteGrid_mono a b N L
  refine ⟨j,hj,hji.1,hji.2,?_,?_⟩
  · have hh := hm hji.1
    rw [continuousLocal_commonFiniteGrid_leftRank,min_eq_left hj.le] at hh
    exact hh
  · have hh := hm hji.2.le
    rw [continuousLocal_commonFiniteGrid_leftRank,min_eq_left (show j+1 ≤ N by omega)] at hh
    exact hh

lemma continuousLocal_commonGrid_right_cell (a b : ℕ → ℝ≥0) (N L i : ℕ)
    (hb0 : b 0=0) (he : a N=b L)
    (hi : i<continuousLocal_commonGridLeftRank a b N L N) :
    ∃ j<L, continuousLocal_commonGridRightRank a b N L j ≤ i ∧
      i<continuousLocal_commonGridRightRank a b N L (j+1) ∧
      b j ≤ continuousLocal_commonFiniteGrid a b N L i ∧
      continuousLocal_commonFiniteGrid a b N L i ≤ b (j+1) := by
  rw [continuousLocal_commonGrid_terminal_rank_eq a b N L he] at hi
  obtain ⟨j,hj,hji⟩ := continuousLocal_finite_blocks_cover
    (continuousLocal_commonGridRightRank a b N L) L i
    (by rw [continuousLocal_commonGridRightRank_zero a b N L hb0];exact Nat.zero_le i) hi
  have hm := continuousLocal_commonFiniteGrid_mono a b N L
  refine ⟨j,hj,hji.1,hji.2,?_,?_⟩
  · have hh := hm hji.1
    rw [continuousLocal_commonFiniteGrid_rightRank,min_eq_left hj.le] at hh
    exact hh
  · have hh := hm hji.2.le
    rw [continuousLocal_commonFiniteGrid_rightRank,min_eq_left (show j+1 ≤ L by omega)] at hh
    exact hh

end
end ProSto.Martingales
