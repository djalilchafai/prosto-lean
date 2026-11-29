import ProSto.Basics.IidRealLILArrayStepLaw
import ProSto.Basics.IidRealLILStoppingFieldMeasurable

/-! The actual embedding past fields increase with n, and the actual nth
spatial/clock step is measurable in the next field. This completes the
measurability needed to derive mutual independence from fresh-step independence.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLILArrayPastSigma_monotone {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) :
    Monotone (iidRealLILArrayPastSigma Q G B hB hm) := by
  apply monotone_nat_of_le_succ
  intro n
  let F := iidRealLILPrefixCompletedFiltration Q G B hm (n+1)
  let T := iidRealLILArrayTimes Q G B n
  let U := iidRealLILArrayTimes Q G B (n+1)
  have hT : IsStoppingTime F T := fun t =>
    iidRealLILPrefixCompletedFiltration_mono Q G B hm (Nat.le_succ n) t _
      (iidRealLILArrayTimes_stopping Q G B hB hm n t)
  have hU : IsStoppingTime F U := iidRealLILArrayTimes_stopping Q G B hB hm (n+1)
  exact (iidRealLIL_stoppingSigma_mono _ F
    (iidRealLILPrefixCompletedFiltration_mono Q G B hm (Nat.le_succ n)) T
    (iidRealLILArrayTimes_stopping Q G B hB hm n) hT).trans
      (iidRealLIL_stoppingSigma_mono_time F T U hT hU
        (fun z => iidRealLILArrayTimes_monotone Q G B z (Nat.le_succ n)))

theorem iidRealLIL_array_step_measurable_next_past {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) (n : ℕ) :
    Measurable[iidRealLILArrayPastSigma Q G B hB hm (n+1)] (iidRealLILArrayStep Q G B n) := by
  let P := iidRealLILAuxiliaryProduct Q G
  let S := NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) P
  let F := iidRealLILPrefixCompletedFiltration Q G B hm (n+1)
  let T := iidRealLILArrayTimes Q G B n
  let U := iidRealLILArrayTimes Q G B (n+1)
  let BP : ℝ≥0 → S → ℝ := fun t z => B t z.1
  letI := brownian_completion_isProbability P
  have hT : IsStoppingTime F T := fun t =>
    iidRealLILPrefixCompletedFiltration_mono Q G B hm (Nat.le_succ n) t _
      (iidRealLILArrayTimes_stopping Q G B hB hm n t)
  have hU : IsStoppingTime F U := iidRealLILArrayTimes_stopping Q G B hB hm (n+1)
  have hle := iidRealLIL_stoppingSigma_mono_time F T U hT hU
    (fun z => iidRealLILArrayTimes_monotone Q G B z (Nat.le_succ n))
  have hFB := iidRealLILPrefixCompleted_filtered_Brownian Q G B hB hm (n+1)
  have hadapt (t : ℝ≥0) : Measurable[F t] (BP t) :=
    (measurable_pi_apply (0 : Fin 1)).comp (hFB.adapted t)
  have hc := (iidRealLILPrefixCompleted_isBrownian Q G B hB).cont
  have hfin := iidRealLILArrayTimes_finite Q G B hB hm
  have hBPrev := (iidRealLIL_stopped_value_measurable P.completion F
    (iidRealLILPrefixCompleted_complete Q G B hm (n+1)) BP hadapt hc T hT
    (hfin.mono fun _ h => h n)).mono hle le_rfl
  have hBNext := iidRealLIL_stopped_value_measurable P.completion F
    (iidRealLILPrefixCompleted_complete Q G B hm (n+1)) BP hadapt hc U hU
    (hfin.mono fun _ h => h (n+1))
  have hClockPrev := ((ENNReal.measurable_toNNReal.comp
    (brownian_stopping_time_measurable_in_source_sigma F T hT)).coe_nnreal_real).mono hle le_rfl
  have hClockNext := (ENNReal.measurable_toNNReal.comp
    (brownian_stopping_time_measurable_in_source_sigma F U hU)).coe_nnreal_real
  exact (hBNext.sub hBPrev).prodMk (hClockNext.sub hClockPrev)

end ProSto.Basics
