import ProSto.Basics.IidRealLILArrayFreshPath
import ProSto.Basics.IidRealLILRandomizedExit

/-! The actual spatial and clock increments of the recursively constructed
embedding times agree AE with the measurable exit map of the fresh driving
path and actual interval coordinate. Whole-path AE identities are used at
the actual random times, rather than coordinatewise representative guesses.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILPathExitStep (z : C(ℝ≥0, ℝ) × (ℝ≥0 × ℝ≥0)) : ℝ × ℝ :=
  (iidRealLILPathExitValue z, iidRealLILPathExitDuration z)

theorem iidRealLILPathExitStep_measurable : Measurable iidRealLILPathExitStep :=
  iidRealLILPathExitValue_measurable.prodMk iidRealLILPathExitDuration_measurable

def iidRealLILArrayStep {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (G : Measure (ℝ≥0 × ℝ≥0)) (B : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (z : NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) (iidRealLILAuxiliaryProduct Q G)) : ℝ × ℝ :=
  (B (iidRealLILArrayTimes Q G B (n+1) z).toNNReal z.1 - B (iidRealLILArrayTimes Q G B n z).toNNReal z.1,
    ((iidRealLILArrayTimes Q G B (n+1) z).toNNReal : ℝ) -
      ((iidRealLILArrayTimes Q G B n z).toNNReal : ℝ))

theorem iidRealLIL_level_hit_congr {Ω A : Type*}
    (B : ℝ≥0 → Ω → ℝ) (C : ℝ≥0 → A → ℝ) (ω : Ω) (a : A)
    (he : ∀ t, B t ω = C t a) (r : ℝ) :
    brownianLevelHittingTime B r ω = brownianLevelHittingTime C r a := by
  have hs : {t : ℝ≥0 | B t ω = r} = {t : ℝ≥0 | C t a = r} := by
    ext t
    change (B t ω = r) ↔ (C t a = r)
    rw [he t]
  unfold brownianLevelHittingTime
  rw [hs]

theorem iidRealLIL_array_step_reconstruction {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) (n : ℕ)
    (Y : NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) (iidRealLILAuxiliaryProduct Q G) → C(ℝ≥0, ℝ))
    (heY : ∀ᵐ z ∂(iidRealLILAuxiliaryProduct Q G).completion, ∀ t,
      Y z t = iidRealLILShiftedAfterStop (fun s z => B s z.1) (iidRealLILArrayTimes Q G B n) t z) :
    iidRealLILArrayStep Q G B n =ᵐ[(iidRealLILAuxiliaryProduct Q G).completion]
      fun z => iidRealLILPathExitStep (Y z, z.2 n) := by
  let P := iidRealLILAuxiliaryProduct Q G
  let S := NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) P
  let F := iidRealLILPrefixCompletedFiltration Q G B hm (n+1)
  let T := iidRealLILArrayTimes Q G B n
  let BP : ℝ≥0 → S → ℝ := fun t z => B t z.1
  let D := iidRealLILShiftedAfterStop BP T
  letI := brownian_completion_isProbability P
  have hFB := iidRealLILPrefixCompleted_filtered_Brownian Q G B hB hm (n+1)
  have hBc := iidRealLILPrefixCompleted_isBrownian Q G B hB
  have hmBc (t : ℝ≥0) : Measurable (BP t) :=
    ((measurable_pi_apply (0 : Fin 1)).comp (hFB.adapted t)).mono (F.le t) le_rfl
  have hstop : IsStoppingTime F T := fun t =>
    iidRealLILPrefixCompletedFiltration_mono Q G B hm (Nat.le_succ n) t _
      (iidRealLILArrayTimes_stopping Q G B hB hm n t)
  have hfinite : ∀ᵐ z ∂P.completion, T z < ∞ :=
    (iidRealLILArrayTimes_finite Q G B hB hm).mono fun _ h => h n
  have hrec := iidRealLILSuccessiveExit_finite_shift P.completion F BP hBc hmBc hFB T hstop hfinite
    (fun z => (z.2 n).1) (fun z => (z.2 n).2)
  filter_upwards [heY, hrec, hfinite] with z hy hr hf
  let η := iidRealLILIntervalExit D (z.2 n).1 (z.2 n).2 z
  change iidRealLILArrayTimes Q G B (n+1) z < ∞ ∧
    iidRealLILArrayTimes Q G B (n+1) z = T z + η ∧
    (B (iidRealLILArrayTimes Q G B (n+1) z).toNNReal z.1 - B (T z).toNNReal z.1) =
      D η.toNNReal z at hr
  have hη : iidRealLILPathExit (Y z, z.2 n) = η := by
    unfold iidRealLILPathExit iidRealLILIntervalExit
    rw [iidRealLIL_level_hit_congr _ D (Y z) z (fun t => hy t),
      iidRealLIL_level_hit_congr _ D (Y z) z (fun t => hy t)]
    rfl
  have he : iidRealLILArrayTimes Q G B (n+1) z = T z + η := hr.2.1
  have hηfin : η ≠ ∞ := (ENNReal.add_ne_top.mp (he ▸ hr.1.ne)).2
  apply Prod.ext
  · change _ = Y z (iidRealLILPathExit (Y z, z.2 n)).toNNReal
    rw [hη, hy]
    exact hr.2.2
  · change ((iidRealLILArrayTimes Q G B (n+1) z).toNNReal : ℝ) - ((T z).toNNReal : ℝ) =
        ((iidRealLILPathExit (Y z, z.2 n)).toNNReal : ℝ)
    rw [he, hη, ENNReal.toNNReal_add hf.ne hηfin, NNReal.coe_add]
    ring

end ProSto.Basics
