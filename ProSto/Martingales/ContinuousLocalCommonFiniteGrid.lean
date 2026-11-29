import ProSto.Martingales.ContinuousLocalSortedFiniteGrid
import ProSto.Martingales.ContinuousLocalVariableGridRefinement

/-! Concrete sorted-union refinements for arbitrary finite time grids.
Repeated grid points are retained by the coarse rank maps and become empty
blocks; no refinement or predictable-transform identity is supplied. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_commonGridSet (a b : ℕ → ℝ≥0) (N L : ℕ) : Finset ℝ≥0 := by
  classical
  exact (Finset.range (N+1)).image a ∪ (Finset.range (L+1)).image b

lemma continuousLocal_commonGridSet_left (a b : ℕ → ℝ≥0) (N L i : ℕ) (hi : i ≤ N) :
    a i ∈ continuousLocal_commonGridSet a b N L := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)

lemma continuousLocal_commonGridSet_nonempty (a b : ℕ → ℝ≥0) (N L : ℕ) :
    (continuousLocal_commonGridSet a b N L).Nonempty :=
  ⟨a 0,continuousLocal_commonGridSet_left a b N L 0 (Nat.zero_le N)⟩

def continuousLocal_commonFiniteGrid (a b : ℕ → ℝ≥0) (N L : ℕ) : ℕ → ℝ≥0 :=
  continuousLocal_sortedFiniteGrid (continuousLocal_commonGridSet a b N L)
    (continuousLocal_commonGridSet_nonempty a b N L)

def continuousLocal_commonGridLeftRank (a b : ℕ → ℝ≥0) (N L i : ℕ) : ℕ :=
  continuousLocal_finiteGridRank (continuousLocal_commonGridSet a b N L) (a (min i N))
    (continuousLocal_commonGridSet_left a b N L (min i N) (min_le_right _ _))

lemma continuousLocal_commonFiniteGrid_mono (a b : ℕ → ℝ≥0) (N L : ℕ) :
    Monotone (continuousLocal_commonFiniteGrid a b N L) :=
  continuousLocal_sortedFiniteGrid_mono _ _

lemma continuousLocal_commonGridLeftRank_mono (a b : ℕ → ℝ≥0) (N L : ℕ)
    (ha : Monotone a) : Monotone (continuousLocal_commonGridLeftRank a b N L) := by
  intro i j hij
  exact continuousLocal_finiteGridRank_mono _ _ _ _ _
    (ha (min_le_min hij le_rfl))

lemma continuousLocal_commonFiniteGrid_leftRank (a b : ℕ → ℝ≥0) (N L i : ℕ) :
    continuousLocal_commonFiniteGrid a b N L (continuousLocal_commonGridLeftRank a b N L i)=a (min i N) :=
  continuousLocal_sortedFiniteGrid_rank _ _ _ _

lemma continuousLocal_gridLeft_clamp {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (a : ℕ → ℝ≥0) (N : ℕ) (ω : Ω) :
    continuousLocal_gridTransform M (fun i => a (min i N)) (fun i => M (a (min i N))) N ω=
      continuousLocal_gridTransform M a (fun i => M (a i)) N ω := by
  unfold continuousLocal_gridTransform continuousLocal_gridTerm
  apply Finset.sum_congr rfl
  intro i hi
  have hiN : i<N := Finset.mem_range.mp hi
  simp only [min_eq_left hiN.le,min_eq_left (show i+1 ≤ N by omega)]

lemma continuousLocal_commonFiniteGrid_left_transform {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (a b : ℕ → ℝ≥0) (N L : ℕ) (ha : Monotone a) (ω : Ω) :
    continuousLocal_gridTransform M (continuousLocal_commonFiniteGrid a b N L)
      (continuousLocal_variableBlockWeight M (fun i => a (min i N))
        (continuousLocal_commonGridLeftRank a b N L) N)
      (continuousLocal_commonGridLeftRank a b N L N) ω=
      continuousLocal_gridTransform M a (fun i => M (a i)) N ω := by
  rw [continuousLocal_variable_gridLeft_refinement M _ _ _
    (continuousLocal_commonGridLeftRank_mono a b N L ha)
    (continuousLocal_commonFiniteGrid_leftRank a b N L) N ω]
  exact continuousLocal_gridLeft_clamp M a N ω

lemma continuousLocal_commonGridSet_right (a b : ℕ → ℝ≥0) (N L i : ℕ) (hi : i ≤ L) :
    b i ∈ continuousLocal_commonGridSet a b N L := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)

def continuousLocal_commonGridRightRank (a b : ℕ → ℝ≥0) (N L i : ℕ) : ℕ :=
  continuousLocal_finiteGridRank (continuousLocal_commonGridSet a b N L) (b (min i L))
    (continuousLocal_commonGridSet_right a b N L (min i L) (min_le_right _ _))

lemma continuousLocal_commonGridRightRank_mono (a b : ℕ → ℝ≥0) (N L : ℕ)
    (hb : Monotone b) : Monotone (continuousLocal_commonGridRightRank a b N L) := by
  intro i j hij
  exact continuousLocal_finiteGridRank_mono _ _ _ _ _
    (hb (min_le_min hij le_rfl))

lemma continuousLocal_commonFiniteGrid_rightRank (a b : ℕ → ℝ≥0) (N L i : ℕ) :
    continuousLocal_commonFiniteGrid a b N L (continuousLocal_commonGridRightRank a b N L i)=b (min i L) :=
  continuousLocal_sortedFiniteGrid_rank _ _ _ _

lemma continuousLocal_commonFiniteGrid_right_transform {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (a b : ℕ → ℝ≥0) (N L : ℕ) (hb : Monotone b) (ω : Ω) :
    continuousLocal_gridTransform M (continuousLocal_commonFiniteGrid a b N L)
      (continuousLocal_variableBlockWeight M (fun i => b (min i L))
        (continuousLocal_commonGridRightRank a b N L) L)
      (continuousLocal_commonGridRightRank a b N L L) ω=
      continuousLocal_gridTransform M b (fun i => M (b i)) L ω := by
  rw [continuousLocal_variable_gridLeft_refinement M _ _ _
    (continuousLocal_commonGridRightRank_mono a b N L hb)
    (continuousLocal_commonFiniteGrid_rightRank a b N L) L ω]
  exact continuousLocal_gridLeft_clamp M b L ω

lemma continuousLocal_commonGrid_terminal_rank_eq (a b : ℕ → ℝ≥0) (N L : ℕ)
    (he : a N=b L) :
    continuousLocal_commonGridLeftRank a b N L N=continuousLocal_commonGridRightRank a b N L L := by
  unfold continuousLocal_commonGridLeftRank continuousLocal_commonGridRightRank
  simp only [min_self]
  exact congrArg (fun z : continuousLocal_commonGridSet a b N L =>
    (((continuousLocal_commonGridSet a b N L).orderIsoOfFin rfl).symm z : ℕ)) (Subtype.ext he)

end
end ProSto.Martingales
