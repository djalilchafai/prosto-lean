import ProSto.Basics.StableLevyOriginalLargeJumpLinearCentering
import ProSto.Basics.StableLevyJ1RealFiniteJumpPaths
import ProSto.Basics.StableLevyJ1LinearDriftContinuity

/-! Exact finite-jump representation of the original deterministic-clock
large walk. Original marks and the (j+1)/n jump indexing are retained,
including equality at a terminal observation time. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Brownian

theorem stableLevy_original_finite_jump_sum (Y : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (T : ℝ≥0) (hT : 0 < T) (k : ℕ) (hk : donskerFloorClock n T ≤ k) (t : StableLevyJ1Time) :
    (∑ j : Fin k,if ((j.val : ℝ)+1)/((n : ℝ)*(T : ℝ)) ≤ (t : ℝ) then Y j.val else 0) =
      ∑ j ∈ Finset.range (donskerFloorClock n (stableLevyJ1ScaledTime T t)),Y j := by
  let s := stableLevyJ1ScaledTime T t
  have hs : s ≤ T := mul_le_of_le_one_right (show (0 : ℝ≥0) ≤ T from bot_le)
    (show (⟨t.val,t.property.1⟩ : ℝ≥0) ≤ 1 from t.property.2)
  have hm : donskerFloorClock n s ≤ k := (donskerFloorClock_mono n hs).trans hk
  have hnT : 0 < (n : ℝ)*(T : ℝ) := mul_pos (Nat.cast_pos.mpr hn) hT
  have he (j : Fin k) : ((j.val : ℝ)+1)/((n : ℝ)*(T : ℝ)) ≤ (t : ℝ) ↔
      j.val < donskerFloorClock n s := by
    rw [div_le_iff₀ hnT]
    have hx : (t : ℝ)*((n : ℝ)*(T : ℝ)) = (n : ℝ)*(s : ℝ) := by change _ = (n : ℝ)*((T : ℝ)*(t : ℝ));ring
    rw [hx]
    have hcast : ((j.val : ℝ)+1) = ((j.val+1 : ℕ) : ℝ) := by norm_num
    rw [hcast,← Nat.le_floor_iff (by positivity : 0 ≤ (n : ℝ)*(s : ℝ))]
    exact Nat.succ_le_iff
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < donskerFloorClock n s then Y j else 0),← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_range]
  exact ⟨fun h => h.2,fun h => ⟨h.trans_le hm,h⟩⟩

theorem stableLevyOriginalLargeLinearJ1Trajectory_finite_jumps {Ω : Type*}
    (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (hn : 0 < n)
    (T : ℝ≥0) (hT : 0 < T) (k : ℕ) (hk : donskerFloorClock n T ≤ k) (ω : Ω) :
    stableLevyOriginalLargeLinearJ1Trajectory X μ a ε n T ω =
      stableLevyJ1AddLinearDrift (-(n : ℝ)*stableLevyOriginalLargeMean μ a ε n*(T : ℝ))
        (stableLevyJ1RealFiniteJumpPath
          (fun j : Fin k => ((j.val : ℝ)+1)/((n : ℝ)*(T : ℝ)))
          (fun j => stableLevyOriginalLargeTransform a ε n (X j.val ω))) := by
  apply StableLevyJ1Path.ext
  funext t
  change stableLevyOriginalLargeLinearWalk X μ a ε n (stableLevyJ1ScaledTime T t) ω =
    (-(n : ℝ)*stableLevyOriginalLargeMean μ a ε n*(T : ℝ))*(t : ℝ)+
      (stableLevyJ1RealFiniteJumpPath _ _).val t
  rw [stableLevyJ1RealFiniteJumpPath_apply,stableLevy_original_finite_jump_sum (fun j => stableLevyOriginalLargeTransform a ε n (X j ω)) n hn T hT k hk t]
  unfold stableLevyOriginalLargeLinearWalk
  change _- (n : ℝ)*((T : ℝ)*(t : ℝ))*stableLevyOriginalLargeMean μ a ε n = _
  ring

end ProSto.Basics
