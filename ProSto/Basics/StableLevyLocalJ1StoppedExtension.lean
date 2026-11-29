import ProSto.Basics.StableLevyLocalJ1UnitClampOrder
import ProSto.Basics.StableLevyLocalJ1MetricSpace

/-! Actual constant-after-horizon extensions of finite cadlag paths are
cadlag on the half-line, including a possible terminal jump. This is a
construction, not an assumed continuity theorem for path topologies. -/
open Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyLocalJ1_stopped_extension_isCadlag (H : ℝ≥0) (hH : 0 < H) (x : StableLevyJ1Path) :
    IsCadlag (x.val ∘ stableLevyLocalJ1UnitClamp H) := by
  constructor
  · intro t
    by_cases ht : t < H
    · have htime : Tendsto (stableLevyLocalJ1UnitClamp H) (𝓝[Ioi t] t)
          (𝓝[Ioi (stableLevyLocalJ1UnitClamp H t)] (stableLevyLocalJ1UnitClamp H t)) :=
        tendsto_nhdsWithin_iff.mpr ⟨(stableLevyLocalJ1UnitClamp_continuous H).continuousWithinAt.tendsto,
          by filter_upwards [self_mem_nhdsWithin] with s hs;exact stableLevyLocalJ1UnitClamp_lt H hH t s ht hs⟩
      exact (x.cadlag.isRightContinuous _).tendsto.comp htime
    · have hHt : H ≤ t := le_of_not_gt ht
      change Tendsto (fun s => x.val (stableLevyLocalJ1UnitClamp H s)) (𝓝[Ioi t] t)
        (𝓝 (x.val (stableLevyLocalJ1UnitClamp H t)))
      rw [stableLevyLocalJ1UnitClamp_after H hH t hHt]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [stableLevyLocalJ1UnitClamp_after H hH s (hHt.trans hs.le)]
  · intro t
    by_cases ht : t ≤ H
    · obtain ⟨l,hl⟩ := x.cadlag.tendsto_nhdsLT (stableLevyLocalJ1UnitClamp H t)
      have htime : Tendsto (stableLevyLocalJ1UnitClamp H) (𝓝[Iio t] t)
          (𝓝[Iio (stableLevyLocalJ1UnitClamp H t)] (stableLevyLocalJ1UnitClamp H t)) :=
        tendsto_nhdsWithin_iff.mpr ⟨(stableLevyLocalJ1UnitClamp_continuous H).continuousWithinAt.tendsto,
          by filter_upwards [self_mem_nhdsWithin] with s hs;exact stableLevyLocalJ1UnitClamp_lt H hH s t (hs.trans_le ht) hs⟩
      exact ⟨l,hl.comp htime⟩
    · refine ⟨x.val 1,?_⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [(eventually_gt_nhds (lt_of_not_ge ht)).filter_mono nhdsWithin_le_nhds] with s hs
      change x.val 1 = x.val (stableLevyLocalJ1UnitClamp H s)
      rw [stableLevyLocalJ1UnitClamp_after H hH s hs.le]

def stableLevyLocalJ1StoppedExtension (H : ℝ≥0) (hH : 0 < H) (x : StableLevyJ1Path) : StableLevyLocalJ1Path :=
  ⟨x.val ∘ stableLevyLocalJ1UnitClamp H,stableLevyLocalJ1_stopped_extension_isCadlag H hH x⟩

theorem stableLevyLocalJ1StoppedExtension_before (H : ℝ≥0) (hH : 0 < H) (x : StableLevyLocalJ1Path)
    (t : ℝ≥0) (ht : t ≤ H) :
    (stableLevyLocalJ1StoppedExtension H hH (stableLevyLocalJ1Restriction x H)).val t = x.val t := by
  change x.val (stableLevyJ1ScaledTime H (stableLevyLocalJ1UnitClamp H t)) = x.val t
  rw [stableLevyLocalJ1UnitClamp_scaled_eq H hH t ht]

end ProSto.Basics
