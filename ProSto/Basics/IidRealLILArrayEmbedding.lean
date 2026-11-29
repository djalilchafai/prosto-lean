import ProSto.Basics.IidRealLILPrefixCompletedBrownian
import ProSto.Basics.IidRealLILActualEmbeddingTimes

/-! Recursive exits using the actual iid interval array. At the nth stop
only the first n intervals have been revealed. All stopping and finiteness
assertions are derived in these specific prefix filtrations.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILArrayTimes {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (G : Measure (ℝ≥0 × ℝ≥0)) (B : ℝ≥0 → Ω → ℝ) :
    ℕ → NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) (iidRealLILAuxiliaryProduct Q G) → ℝ≥0∞ :=
  iidRealLILEmbeddingTimes (fun t z => B t z.1) (fun n z => (z.2 n).1) (fun n z => (z.2 n).2)

theorem iidRealLILArrayTimes_stopping {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) (n : ℕ) :
    IsStoppingTime (iidRealLILPrefixCompletedFiltration Q G B hm n) (iidRealLILArrayTimes Q G B n) := by
  let P := iidRealLILAuxiliaryProduct Q G
  letI := brownian_completion_isProbability P
  have hFB (k : ℕ) := iidRealLILPrefixCompleted_filtered_Brownian Q G B hB hm k
  have hBc := iidRealLILPrefixCompleted_isBrownian Q G B hB
  induction n with
  | zero => exact isStoppingTime_const _ 0
  | succ n ih =>
      have hstop : IsStoppingTime (iidRealLILPrefixCompletedFiltration Q G B hm (n+1))
          (iidRealLILArrayTimes Q G B n) := fun t =>
        iidRealLILPrefixCompletedFiltration_mono Q G B hm (Nat.le_succ n) t _ (ih t)
      have hadapt (t : ℝ≥0) : Measurable[iidRealLILPrefixCompletedFiltration Q G B hm (n+1) t]
          (fun z : NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) P => B t z.1) :=
        (measurable_pi_apply (0 : Fin 1)).comp ((hFB (n+1)).adapted t)
      have hcoord := iidRealLILPrefixCompleted_coordinate Q G B hm (n+1)
        (⟨n, Nat.lt_succ_self n⟩ : Fin (n+1)) 0
      exact iidRealLILSuccessiveExit_isStoppingTime P.completion _
        (iidRealLILPrefixCompleted_complete Q G B hm (n+1)) _ hadapt hBc.cont _ hstop _ _
        (measurable_fst.comp hcoord) (measurable_snd.comp hcoord)

theorem iidRealLILArrayTimes_finite {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ z ∂(iidRealLILAuxiliaryProduct Q G).completion, ∀ n, iidRealLILArrayTimes Q G B n z < ∞ := by
  let P := iidRealLILAuxiliaryProduct Q G
  letI := brownian_completion_isProbability P
  have hFB (k : ℕ) := iidRealLILPrefixCompleted_filtered_Brownian Q G B hB hm k
  have hBc := iidRealLILPrefixCompleted_isBrownian Q G B hB
  apply ae_all_iff.mpr
  intro n
  induction n with
  | zero => exact Filter.Eventually.of_forall fun _ => by simp [iidRealLILArrayTimes, iidRealLILEmbeddingTimes]
  | succ n ih =>
      have hstop : IsStoppingTime (iidRealLILPrefixCompletedFiltration Q G B hm (n+1))
          (iidRealLILArrayTimes Q G B n) := fun t =>
        iidRealLILPrefixCompletedFiltration_mono Q G B hm (Nat.le_succ n) t _
          (iidRealLILArrayTimes_stopping Q G B hB hm n t)
      have hmBc (t : ℝ≥0) : Measurable
          (fun z : NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) P => B t z.1) :=
        ((measurable_pi_apply (0 : Fin 1)).comp ((hFB (n+1)).adapted t)).mono
          ((iidRealLILPrefixCompletedFiltration Q G B hm (n+1)).le t) le_rfl
      exact (iidRealLILSuccessiveExit_finite_shift P.completion _ _ hBc hmBc (hFB (n+1))
        _ hstop ih (fun z => (z.2 n).1) (fun z => (z.2 n).2)).mono fun _ h => h.1

theorem iidRealLILArrayTimes_monotone {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (G : Measure (ℝ≥0 × ℝ≥0)) (B : ℝ≥0 → Ω → ℝ)
    (z : NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) (iidRealLILAuxiliaryProduct Q G)) :
    Monotone (fun n => iidRealLILArrayTimes Q G B n z) :=
  iidRealLILEmbeddingTimes_monotone _ _ _ z

end ProSto.Basics
