import Mathlib.Data.Finset.Sort
import Mathlib

/-! Actual sorted finite time sets, extended constantly after their last
point. Rank and evaluation are derived from the finite order isomorphism;
no common-refinement existence contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_sortedFiniteGrid (s : Finset ℝ≥0) (hne : s.Nonempty) (i : ℕ) : ℝ≥0 := by
  classical
  exact if hi : i<s.card then s.orderEmbOfFin rfl ⟨i,hi⟩ else s.max' hne

lemma continuousLocal_sortedFiniteGrid_mem (s : Finset ℝ≥0) (hne : s.Nonempty) (i : ℕ) :
    continuousLocal_sortedFiniteGrid s hne i ∈ s := by
  classical
  unfold continuousLocal_sortedFiniteGrid
  split_ifs with hi
  · exact s.orderEmbOfFin_mem rfl ⟨i,hi⟩
  · exact s.max'_mem hne

lemma continuousLocal_sortedFiniteGrid_mono (s : Finset ℝ≥0) (hne : s.Nonempty) :
    Monotone (continuousLocal_sortedFiniteGrid s hne) := by
  classical
  intro i j hij
  by_cases hj : j<s.card
  · have hi : i<s.card := hij.trans_lt hj
    simp only [continuousLocal_sortedFiniteGrid,dite_eq_left hi,dite_eq_left hj]
    exact (s.orderEmbOfFin rfl).monotone (show (⟨i,hi⟩ : Fin s.card) ≤ ⟨j,hj⟩ from hij)
  · simp only [continuousLocal_sortedFiniteGrid,dite_eq_right hj]
    exact s.le_max' _ (continuousLocal_sortedFiniteGrid_mem s hne i)

lemma continuousLocal_sortedFiniteGrid_last (s : Finset ℝ≥0) (hne : s.Nonempty) :
    continuousLocal_sortedFiniteGrid s hne (s.card-1)=s.max' hne := by
  classical
  have hp : 0<s.card := Finset.card_pos.mpr hne
  have hi : s.card-1<s.card := by omega
  simpa only [continuousLocal_sortedFiniteGrid,dite_eq_left hi] using s.orderEmbOfFin_last rfl hp

lemma continuousLocal_sortedFiniteGrid_zero (s : Finset ℝ≥0) (hne : s.Nonempty) :
    continuousLocal_sortedFiniteGrid s hne 0=s.min' hne := by
  classical
  have hp : 0<s.card := Finset.card_pos.mpr hne
  simpa only [continuousLocal_sortedFiniteGrid,dite_eq_left hp] using s.orderEmbOfFin_zero rfl hp

def continuousLocal_finiteGridRank (s : Finset ℝ≥0) (x : ℝ≥0) (hx : x ∈ s) : ℕ :=
  ((s.orderIsoOfFin rfl).symm ⟨x,hx⟩ : Fin s.card)

lemma continuousLocal_finiteGridRank_lt (s : Finset ℝ≥0) (x : ℝ≥0) (hx : x ∈ s) :
    continuousLocal_finiteGridRank s x hx<s.card := ((s.orderIsoOfFin rfl).symm ⟨x,hx⟩).isLt

lemma continuousLocal_sortedFiniteGrid_rank (s : Finset ℝ≥0) (hne : s.Nonempty)
    (x : ℝ≥0) (hx : x ∈ s) :
    continuousLocal_sortedFiniteGrid s hne (continuousLocal_finiteGridRank s x hx)=x := by
  classical
  unfold continuousLocal_sortedFiniteGrid
  rw [dite_eq_left (continuousLocal_finiteGridRank_lt s x hx)]
  change ((s.orderIsoOfFin rfl) ((s.orderIsoOfFin rfl).symm ⟨x,hx⟩) : ℝ≥0)=x
  rw [OrderIso.apply_symm_apply]

lemma continuousLocal_finiteGridRank_mono (s : Finset ℝ≥0)
    (x y : ℝ≥0) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
    continuousLocal_finiteGridRank s x hx ≤ continuousLocal_finiteGridRank s y hy :=
  (s.orderIsoOfFin rfl).symm.monotone (show (⟨x,hx⟩ : s) ≤ ⟨y,hy⟩ from hxy)

end
end ProSto.Martingales
