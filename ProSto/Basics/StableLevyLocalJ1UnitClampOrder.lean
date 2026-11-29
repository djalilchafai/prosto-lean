import ProSto.Basics.StableLevyLocalJ1CadlagMeasurability

/-! Exact order behavior of the actual finite-horizon unit clamp. It is
strict below the terminal time and constant thereafter, retaining a
possible terminal jump in stopped extensions. -/
open Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyLocalJ1UnitClamp_val_before (H : ℝ≥0) (hH : 0 < H) (t : ℝ≥0) (ht : t ≤ H) :
    (stableLevyLocalJ1UnitClamp H t).val = (t : ℝ)/(H : ℝ) := by
  exact congrArg Subtype.val (Set.projIcc_of_mem (by norm_num)
    (show (t : ℝ)/(H : ℝ) ∈ Icc (0 : ℝ) 1 from
      ⟨by positivity,(div_le_one (show (0 : ℝ) < H from hH)).mpr ht⟩))

theorem stableLevyLocalJ1UnitClamp_after (H : ℝ≥0) (hH : 0 < H) (t : ℝ≥0) (ht : H ≤ t) :
    stableLevyLocalJ1UnitClamp H t = 1 := by
  exact Set.projIcc_of_right_le (by norm_num) ((one_le_div (show (0 : ℝ) < H from hH)).mpr ht)

theorem stableLevyLocalJ1UnitClamp_lt (H : ℝ≥0) (hH : 0 < H) (s t : ℝ≥0) (hs : s < H) (hst : s < t) :
    stableLevyLocalJ1UnitClamp H s < stableLevyLocalJ1UnitClamp H t := by
  by_cases ht : t ≤ H
  · change (stableLevyLocalJ1UnitClamp H s).val < (stableLevyLocalJ1UnitClamp H t).val
    rw [stableLevyLocalJ1UnitClamp_val_before H hH s hs.le,stableLevyLocalJ1UnitClamp_val_before H hH t ht]
    exact (div_lt_div_iff_of_pos_right (show (0 : ℝ) < H from hH)).mpr hst
  · rw [stableLevyLocalJ1UnitClamp_after H hH t (le_of_not_ge ht)]
    change (stableLevyLocalJ1UnitClamp H s).val < 1
    rw [stableLevyLocalJ1UnitClamp_val_before H hH s hs.le]
    exact (div_lt_one (show (0 : ℝ) < H from hH)).mpr hs

end ProSto.Basics
