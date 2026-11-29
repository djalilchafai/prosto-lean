import ProSto.Poisson.CtmcActualHoldingSumIdentity

/-! Deterministic transfer of the canonical mixture map to the actual
infimum-defined duration and the actual continuous next state. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson

def sourceCtmcPathHoldingExit {E : Type*} (p : ℝ≥0 → E) (n : ℕ) : ℝ × E :=
  (((sourceCtmcContinuousJumpTimes p (n+1) - sourceCtmcContinuousJumpTimes p n).toReal),
    p (sourceCtmcContinuousJumpTimes p (n+1)).toNNReal)

theorem sourceCtmc_actual_holding_exit_identity {E : Type*} [Countable E]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    (z : ℕ → E) (a : E × ℕ → ℝ)
    (hp : ∀ k, 0 < a (z k,k))
    (hb : ∀ b : ℝ, ∃ k, b < sourcePoissonArrival (fun j => a (z j,j)) k)
    (n u : ℕ) (hU : sourceCtmcEmbeddedIndex z n = (u : WithTop ℕ))
    (he : sourceCtmcFirstExitIndex (fun i => z (u+i)) ≠ ⊤) :
    sourceCtmcContinuousJumpTimes (sourceCtmcClockPath z (fun k => a (z k,k))) (n+1) ≠ ∞ ∧
    sourceCtmcPathHoldingExit (sourceCtmcClockPath z (fun k => a (z k,k))) n =
      sourceCtmcCanonicalHoldingExit ((fun i => z (u+i)), (fun i => a (z u,u+i))) := by
  let w : ℕ → ℝ := fun k => a (z k,k)
  let m := sourceCtmcFirstExitCount (fun i => z (u+i))
  have hm : 0 < m := sourceCtmcFirstExitCount_pos he
  have hV : sourceCtmcEmbeddedIndex z (n+1) = ((u+m : ℕ) : WithTop ℕ) :=
    sourceCtmc_actual_run_count z n u hU he
  have hJ := sourceCtmcContinuousJumpTimes_eq_embedded z w hp hb
  have hJn : sourceCtmcContinuousJumpTimes (sourceCtmcClockPath z w) n =
      (sourceCtmcArrivalNN w hp u : ℝ≥0∞) := by
    rw [congrFun hJ n]
    change sourceCtmcClockAt w (sourceCtmcEmbeddedIndex z n) = _
    rw [hU, sourceCtmcClockAt_eq_arrivalNN]
  have hJv : sourceCtmcContinuousJumpTimes (sourceCtmcClockPath z w) (n+1) =
      (sourceCtmcArrivalNN w hp (u+m) : ℝ≥0∞) := by
    rw [congrFun hJ (n+1)]
    change sourceCtmcClockAt w (sourceCtmcEmbeddedIndex z (n+1)) = _
    rw [hV, sourceCtmcClockAt_eq_arrivalNN]
  refine ⟨by rw [hJv]; exact ENNReal.coe_ne_top, ?_⟩
  change sourceCtmcPathHoldingExit (sourceCtmcClockPath z w) n = _
  unfold sourceCtmcPathHoldingExit
  rw [hJn,hJv,ENNReal.toNNReal_coe,sourceCtmcClockPath_at_arrival z w hp hb (u+m)]
  have htime : ((sourceCtmcArrivalNN w hp (u+m) : ℝ≥0∞) -
      (sourceCtmcArrivalNN w hp u : ℝ≥0∞)).toReal =
      sourcePoissonArrival w (u+m) - sourcePoissonArrival w u := by
    rw [ENNReal.toReal_sub_of_le
      (ENNReal.coe_le_coe.mpr ((sourcePoissonArrival_strictMono w hp).monotone (by omega)))
      ENNReal.coe_ne_top]
    rfl
  rw [htime]
  have hsum := sourceCtmc_actual_run_sum z a n u (u+m) hU hV
  simp only [Nat.add_sub_cancel_left] at hsum
  rw [hsum]
  unfold sourceCtmcCanonicalHoldingExit sourceCtmcFirstExitDestination
  change (sourcePoissonArrival (fun i => a (z u,u+i)) m, z (u+m)) =
    (sourcePoissonArrival (fun i => a (z u,u+i)) (m.pred+1), z (u+m))
  rw [show m.pred+1 = m from Nat.succ_pred_eq_of_pos hm]

end ProSto.Poisson
