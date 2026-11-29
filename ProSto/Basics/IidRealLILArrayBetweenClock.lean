import ProSto.Basics.IidRealLILArrayExcursionTail

/-! Actual path oscillations between successive constructed embedding times.
The elapsed shifted-path exit is identified first; the common path identity
and continuous excursion bound are then evaluated at every intervening time.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_array_successor_elapsed_exit {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ z ∂(iidRealLILAuxiliaryProduct Q G).completion, ∀ n,
      iidRealLILArrayTimes Q G B (n+1) z = iidRealLILArrayTimes Q G B n z +
        iidRealLILIntervalExit (iidRealLILShiftedAfterStop (fun s z => B s z.1)
          (iidRealLILArrayTimes Q G B n)) (z.2 n).1 (z.2 n).2 z := by
  let P := iidRealLILAuxiliaryProduct Q G
  let S := NullMeasurableSpace (Ω × (ℕ → ℝ≥0 × ℝ≥0)) P
  let BP : ℝ≥0 → S → ℝ := fun t z => B t z.1
  letI := brownian_completion_isProbability P
  have hfin := iidRealLILArrayTimes_finite Q G B hB hm
  have hBc := iidRealLILPrefixCompleted_isBrownian Q G B hB
  apply ae_all_iff.mpr
  intro n
  let F := iidRealLILPrefixCompletedFiltration Q G B hm (n+1)
  have hFB := iidRealLILPrefixCompleted_filtered_Brownian Q G B hB hm (n+1)
  have hmBc (t : ℝ≥0) : Measurable (BP t) :=
    ((measurable_pi_apply (0 : Fin 1)).comp (hFB.adapted t)).mono (F.le t) le_rfl
  have hstop : IsStoppingTime F (iidRealLILArrayTimes Q G B n) := fun t =>
    iidRealLILPrefixCompletedFiltration_mono Q G B hm (Nat.le_succ n) t _
      (iidRealLILArrayTimes_stopping Q G B hB hm n t)
  exact (iidRealLILSuccessiveExit_finite_shift P.completion F BP hBc hmBc hFB _ hstop
    (hfin.mono fun _ h => h n) (fun z => (z.2 n).1) (fun z => (z.2 n).2)).mono fun _ h => h.2.1

theorem iidRealLIL_array_between_clock_bound {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) (G : Measure (ℝ≥0 × ℝ≥0)) [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B Q) (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ z ∂(iidRealLILAuxiliaryProduct Q G).completion, ∀ n (t : ℝ≥0),
      (iidRealLILArrayTimes Q G B n z).toNNReal ≤ t →
      t ≤ (iidRealLILArrayTimes Q G B (n+1) z).toNNReal →
      iidRealLILArrayExcursionSquare Q G B hB hm n z ≠ ∞ →
      |B t z.1 - B (iidRealLILArrayTimes Q G B n z).toNNReal z.1| ≤
        iidRealLILArrayExcursion Q G B hB hm n z := by
  filter_upwards [iidRealLILArrayTimes_finite Q G B hB hm,
    iidRealLILArrayFreshPath_actual Q G B hB hm,
    iidRealLIL_array_successor_elapsed_exit Q G B hB hm] with z hfin hy he
  intro n t hlo hhi hExc
  let T := iidRealLILArrayTimes Q G B n z
  let U := iidRealLILArrayTimes Q G B (n+1) z
  let w := iidRealLILArrayFreshPath Q G B hB hm n z
  let D := iidRealLILShiftedAfterStop (fun s z => B s z.1) (iidRealLILArrayTimes Q G B n)
  let η := iidRealLILIntervalExit D (z.2 n).1 (z.2 n).2 z
  have hTU : U = T + η := he n
  have hUfin : U ≠ ∞ := (hfin (n+1)).ne
  have hηfin : η ≠ ∞ := (ENNReal.add_ne_top.mp (hTU ▸ hUfin)).2
  have hη : iidRealLILPathExit (w, z.2 n) = η := by
    unfold iidRealLILPathExit iidRealLILIntervalExit
    rw [iidRealLIL_level_hit_congr _ D w z (fun s => hy n s),
      iidRealLIL_level_hit_congr _ D w z (fun s => hy n s)]
    rfl
  have hUreal : U.toNNReal = T.toNNReal + η.toNNReal := by
    rw [hTU, ENNReal.toNNReal_add (hfin n).ne hηfin]
  have hbefore : (((t - T.toNNReal : ℝ≥0)) : ℝ≥0∞) ≤ iidRealLILPathExit (w, z.2 n) := by
    rw [hη, ← ENNReal.coe_toNNReal hηfin, ENNReal.coe_le_coe]
    apply tsub_le_iff_right.mpr
    have hh : t ≤ T.toNNReal + η.toNNReal := hhi.trans_eq hUreal
    simpa only [add_comm] using hh
  have hb := iidRealLIL_excursion_bounds_path_before_exit (w, z.2 n) hExc
    (t - T.toNNReal) hbefore
  have hvalue : w (t - T.toNNReal) = B t z.1 - B T.toNNReal z.1 := by
    have hh := hy n (t - T.toNNReal)
    change w (t - T.toNNReal) = scalarBrownianStoppedShift (fun s z => B s z.1)
      (iidRealLILArrayTimes Q G B n) z (t - T.toNNReal) at hh
    simpa only [T, scalarBrownianStoppedShift, sourceBrownianStoppedShift,
      sourceBrownianStoppedFuture, sourceBrownianStoppedValue, ite_eq_right (hfin n).ne,
      add_zero, add_tsub_cancel_of_le hlo, Pi.sub_apply] using hh
  rw [hvalue] at hb
  exact hb

end ProSto.Basics
