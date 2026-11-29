import ProSto.Basics.StableLevyDenseRightApproxConvergence
import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! A right-continuous real path's actual compact supremum is recovered
from explicit clipped dense observations, including both endpoints. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyCompactDenseTime (T : ℝ≥0) (i : ℕ) : ℝ≥0 := min T (stableLevyCanonicalDenseTimes i)

theorem stableLevy_right_continuous_compact_coordinate_bound (f : ℝ≥0 → ℝ) (hf : IsRightContinuous f)
    (T t : ℝ≥0) (ht : t ≤ T) :
    ENNReal.ofReal ((f t)^2) ≤ ⨆ i : ℕ,ENNReal.ofReal ((f (stableLevyCompactDenseTime T i))^2) := by
  let j := stableLevyDenseRightApprox stableLevyCanonicalDenseTimes stableLevyCanonicalDenseTimes_dense t
  let q : ℕ → ℝ≥0 := fun n => stableLevyCanonicalDenseTimes (j n)
  have hq : Tendsto q atTop (𝓝 t) := stableLevyDenseRightApprox_time_tendsto _ stableLevyCanonicalDenseTimes_dense t
  have hqr (n : ℕ) : t < q n := (stableLevyDenseRightApprox_bounds _ stableLevyCanonicalDenseTimes_dense t n).1
  have hval : Tendsto (fun n => f (min T (q n))) atTop (𝓝 (f t)) := by
    by_cases he : t = T
    · have hconst : (fun n => f (min T (q n))) = fun _ => f t := by
        funext n
        rw [← he,min_eq_left (hqr n).le]
      rw [hconst]
      exact tendsto_const_nhds
    · have hlt : t < T := lt_of_le_of_ne ht he
      have hm : Tendsto (fun n => min T (q n)) atTop (𝓝 t) := by
        simpa only [min_eq_right ht] using (tendsto_const_nhds (x := T)).min hq
      have hw : Tendsto (fun n => min T (q n)) atTop (𝓝[Ioi t] t) := tendsto_nhdsWithin_iff.mpr
        ⟨hm,Eventually.of_forall (fun n => lt_min hlt (hqr n))⟩
      exact (hf t).tendsto.comp hw
  have hs : Tendsto (fun n => ENNReal.ofReal ((f (min T (q n)))^2)) atTop
      (𝓝 (ENNReal.ofReal ((f t)^2))) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hval.pow 2)
  apply le_of_tendsto hs
  exact Eventually.of_forall (fun n => le_iSup (fun i => ENNReal.ofReal ((f (stableLevyCompactDenseTime T i))^2)) (j n))

theorem stableLevy_right_continuous_compact_supremum (f : ℝ≥0 → ℝ) (hf : IsRightContinuous f) (T : ℝ≥0) :
    (⨆ t : Iic T,ENNReal.ofReal ((f t.val)^2)) =
      ⨆ i : ℕ,ENNReal.ofReal ((f (stableLevyCompactDenseTime T i))^2) := by
  apply le_antisymm
  · exact iSup_le (fun t => stableLevy_right_continuous_compact_coordinate_bound f hf T t.val t.property)
  · exact iSup_le (fun i => le_iSup (fun t : Iic T => ENNReal.ofReal ((f t.val)^2))
      ⟨stableLevyCompactDenseTime T i,show min T (stableLevyCanonicalDenseTimes i) ≤ T from min_le_left _ _⟩)

end ProSto.Basics
