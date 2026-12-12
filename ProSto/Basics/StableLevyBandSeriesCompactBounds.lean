import ProSto.Basics.StableLevyBandSeriesGoodSet
import ProSto.Basics.StableLevyCadlagSummableSeries
import Mathlib.Analysis.Normed.Group.Bounded

/-! The actual good-set envelope gives a summable bound on every compact
interval. The finitely many exceptional bands are bounded using their
proved cadlag paths, rather than imposing an extra sample-path contract. -/
open MeasureTheory ProbabilityTheory Real Set Filter Bornology
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyBandSeriesGood_compact_summable_bound (α p : ℝ) (hα2 : α < 2)
    (z : StableLevyBandSeriesSample) (hz : stableLevyBandSeriesGood α p z) (T : ℝ≥0) :
    ∃ B : ℕ → ℝ,Summable B ∧ ∀ j t,t ≤ T → ‖stableLevyDyadicBandProcess α p j z t‖ ≤ B j := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (stableLevyBandSeriesGood_eventual_bound α p z hz T)
  have hC (j : ℕ) : ∃ C > 0,∀ t : ℝ≥0,t ≤ T → ‖stableLevyDyadicBandProcess α p j z t‖ ≤ C := by
    obtain ⟨C,hC,hb⟩ := (isBounded_image_of_isCadlag_of_isCompact (stableLevyDyadicBandProcess_isCadlag α p j z)
      (show IsCompact (Iic T) from by
        have he : Iic T = Icc 0 T := by ext t;simp
        rw [he]
        exact isCompact_Icc)).exists_pos_norm_le
    exact ⟨C,hC,fun t ht => hb _ ⟨t,ht,rfl⟩⟩
  choose C hCpos hCb using hC
  let B : ℕ → ℝ := fun j => if j < N then C j else stableLevyDyadicBandEnvelope α j
  have hB : Summable B := by
    apply (stableLevyDyadicBandEnvelope_summable α hα2).of_norm_bounded_eventually_nat
    apply eventually_atTop.mpr
    refine ⟨N,fun j hj => ?_⟩
    dsimp only [B]
    rw [ite_eq_right (not_lt.mpr hj),Real.norm_eq_abs,abs_of_pos (stableLevyDyadicBandEnvelope_pos α j)]
  refine ⟨B,hB,fun j t ht => ?_⟩
  dsimp only [B]
  split_ifs with hj
  · exact hCb j t ht
  · exact hN j (Nat.le_of_not_gt hj) t ht

theorem stableLevyBandSeriesGood_pointwise_summable (α p : ℝ) (hα2 : α < 2)
    (z : StableLevyBandSeriesSample) (hz : stableLevyBandSeriesGood α p z) (t : ℝ≥0) :
    Summable (fun j => stableLevyDyadicBandProcess α p j z t) := by
  obtain ⟨B,hB,hbound⟩ := stableLevyBandSeriesGood_compact_summable_bound α p hα2 z hz t
  exact hB.of_norm_bounded (fun j => hbound j t le_rfl)

theorem stableLevyBandSeriesGood_uniform_convergence (α p : ℝ) (hα2 : α < 2)
    (z : StableLevyBandSeriesSample) (hz : stableLevyBandSeriesGood α p z) (T : ℝ≥0) :
    TendstoUniformlyOn (fun N t => ∑ j ∈ Finset.range N,stableLevyDyadicBandProcess α p j z t)
      (fun t => ∑' j,stableLevyDyadicBandProcess α p j z t) atTop (Iic T) :=
  stableLevy_compact_uniform_tsum_of_eventual_bound _ _ (stableLevyDyadicBandEnvelope_summable α hα2) T
    (stableLevyBandSeriesGood_eventual_bound α p z hz T)

theorem stableLevyBandSeriesGood_isCadlag (α p : ℝ) (hα2 : α < 2)
    (z : StableLevyBandSeriesSample) (hz : stableLevyBandSeriesGood α p z) :
    IsCadlag (fun t => ∑' j,stableLevyDyadicBandProcess α p j z t) :=
  stableLevy_cadlag_tsum_of_compact_summable_bound _ (fun j => stableLevyDyadicBandProcess_isCadlag α p j z)
    (fun T => stableLevyBandSeriesGood_compact_summable_bound α p hα2 z hz T)

end ProSto.Basics
