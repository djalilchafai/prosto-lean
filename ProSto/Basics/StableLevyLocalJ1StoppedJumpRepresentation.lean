import ProSto.Basics.StableLevyLocalJ1StoppedExtension
import ProSto.Basics.StableLevyLocalJ1FiniteJumpPaths

/-! Exact physical-time finite-jump representation of stopped finite
J1 paths. Constant extension retains initial and terminal conventions,
including a possible jump at the stopping horizon. -/
open Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyLocalJ1_stopped_cut (H : ℝ≥0) (hH : 0 < H) (u : StableLevyJ1Time) (t : ℝ≥0) :
    stableLevyJ1CutJump u (stableLevyLocalJ1UnitClamp H t) =
      stableLevyLocalJ1CutJump (H*⟨u.val,u.property.1⟩) t := by
  have he : stableLevyLocalJ1UnitClamp H t < u ↔ t < H*⟨u.val,u.property.1⟩ := by
    by_cases ht : t ≤ H
    · change (stableLevyLocalJ1UnitClamp H t).val < u.val ↔ (t : ℝ) < (H : ℝ)*u.val
      rw [stableLevyLocalJ1UnitClamp_val_before H hH t ht,div_lt_iff₀ (show (0 : ℝ) < H from hH)]
      rw [mul_comm]
    · rw [stableLevyLocalJ1UnitClamp_after H hH t (le_of_not_ge ht)]
      have hu : u ≤ 1 := u.property.2
      have htime : H*⟨u.val,u.property.1⟩ ≤ t :=
        (mul_le_of_le_one_right (show (0 : ℝ≥0) ≤ H from bot_le)
          (show (⟨u.val,u.property.1⟩ : ℝ≥0) ≤ 1 from u.property.2)).trans (le_of_not_ge ht)
      simp only [not_lt.mpr hu,not_lt.mpr htime]
  simp only [stableLevyJ1CutJump,stableLevyLocalJ1CutJump,he]

theorem stableLevyLocalJ1_stopped_finite_jump_representation {ι : Type*} [Fintype ι]
    (H : ℝ≥0) (hH : 0 < H) (c : ℝ) (u : ι → StableLevyJ1Time) (z : ι → ℝ) :
    stableLevyLocalJ1StoppedExtension H hH (stableLevyJ1AddConstant c (stableLevyJ1FiniteJumpPath u z)) =
      stableLevyLocalJ1FiniteJumpPath c (fun i => H*⟨(u i).val,(u i).property.1⟩) z := by
  apply StableLevyLocalJ1Path.ext
  funext t
  change c+(∑ i,z i*stableLevyJ1CutJump (u i) (stableLevyLocalJ1UnitClamp H t)) =
    c+(∑ i,z i*stableLevyLocalJ1CutJump (H*⟨(u i).val,(u i).property.1⟩) t)
  simp_rw [stableLevyLocalJ1_stopped_cut H hH]

end ProSto.Basics
