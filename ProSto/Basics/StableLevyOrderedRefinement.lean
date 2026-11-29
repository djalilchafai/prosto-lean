import ProSto.Basics.StableLevyOrderedFiniteLaws

/-! Refinement consistency of actual ordered finite-dimensional laws.
Coarse increments are actual independent sums of fine increments, and
their durations telescope exactly. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyRefinedBlocks {k m : ℕ} (r : Fin (m+1) → Fin (k+1)) (z : Fin k → ℝ)
    (j : Fin m) : ℝ := ∑ i ∈ stableLevyBlockIndices (r j.castSucc) (r j.succ), z i

theorem stableLevyRefinedBlocks_continuous {k m : ℕ} (r : Fin (m+1) → Fin (k+1)) :
    Continuous (stableLevyRefinedBlocks r) := by
  apply continuous_pi
  intro j
  exact continuous_finsetSum _ (fun i _ => continuous_apply i)

theorem stableLevyRefinedBlocks_disjoint {k m : ℕ} (r : Fin (m+1) → Fin (k+1)) (hr : Monotone r) :
    Pairwise (fun i j : Fin m => Disjoint
      (stableLevyBlockIndices (r i.castSucc) (r i.succ))
      (stableLevyBlockIndices (r j.castSucc) (r j.succ))) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro a hai haj
  simp only [stableLevyBlockIndices,Finset.mem_filter,Finset.mem_univ,true_and] at hai haj
  rcases lt_or_gt_of_ne hij with h | h
  · have hh := hr (show i.succ ≤ j.castSucc by exact_mod_cast h)
    omega
  · have hh := hr (show j.succ ≤ i.castSucc by exact_mod_cast h)
    omega

theorem stableLevyRefinedBlocks_cumulative {k m : ℕ} (r : Fin (m+1) → Fin (k+1))
    (hr : Monotone r) (hr0 : r 0 = 0) (z : Fin k → ℝ) (j : Fin (m+1)) :
    stableLevyCumulativeVector (stableLevyRefinedBlocks r z) j = stableLevyCumulativeVector z (r j) := by
  have he : stableLevyRefinedBlocks r z = fun i =>
      stableLevyCumulativeVector z (r i.succ)-stableLevyCumulativeVector z (r i.castSucc) := by
    funext i
    exact stableLevy_block_sum_eq_sub z _ _ (hr (by exact_mod_cast Nat.le_succ i.val))
  rw [he,stableLevyCumulativeVector_telescope (fun l => stableLevyCumulativeVector z (r l)) j,
    hr0,stableLevyCumulativeVector_zero,sub_zero]

theorem stableLevyOrderedValueLaw_refinement {k m : ℕ} (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : Fin (k+1) → ℝ≥0) (hu : Monotone u)
    (r : Fin (m+1) → Fin (k+1)) (hr : Monotone r) (hr0 : r 0 = 0) :
    (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 u).map (fun x => fun j => x (r j)) =
      stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 (u ∘ r) := by
  let d : Fin k → ℝ≥0 := fun i => u i.succ-u i.castSucc
  let s : Fin m → Finset (Fin k) := fun j => stableLevyBlockIndices (r j.castSucc) (r j.succ)
  have hg := stableLevyFiniteIncrementLaw_grouped α p hα hα2 hp0 hp1 d s
    (stableLevyRefinedBlocks_disjoint r hr)
  have he (j : Fin m) : (∑ i ∈ s j, d i) = u (r j.succ)-u (r j.castSucc) :=
    stableLevy_block_gap_sum u hu _ _ (hr (by exact_mod_cast Nat.le_succ j.val))
  have hmap : (stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 u).map
      (stableLevyRefinedBlocks r) = stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 (u ∘ r) := by
    have hh := hg.map_eq
    simp_rw [he] at hh
    exact hh
  rw [stableLevyOrderedValueLaw,
    Measure.map_map (by fun_prop) (stableLevyCumulativeVector_continuous k).measurable]
  have hfun : (fun x : Fin (k+1) → ℝ => fun j => x (r j)) ∘ stableLevyCumulativeVector =
      stableLevyCumulativeVector ∘ stableLevyRefinedBlocks r := by
    funext z j
    exact (stableLevyRefinedBlocks_cumulative r hr hr0 z j).symm
  rw [hfun,← Measure.map_map (stableLevyCumulativeVector_continuous m).measurable
    (stableLevyRefinedBlocks_continuous r).measurable,hmap]
  rfl

end ProSto.Basics
