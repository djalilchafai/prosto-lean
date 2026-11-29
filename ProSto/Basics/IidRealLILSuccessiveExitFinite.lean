import ProSto.Basics.IidRealLILSuccessiveExitShift

/-! Finiteness and exact increment reconstruction for actual successive
Brownian exits. Strong Markov derives the shifted Brownian process; its
simultaneous hitting property handles random levels without a law contract.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLILSuccessiveExit_finite_shift {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (hFB : IsSourceFilteredBrownian 1 P F (fun t ω (_ : Fin 1) => B t ω))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (hf : ∀ᵐ ω ∂P, T ω < ∞)
    (a b : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P, iidRealLILSuccessiveExit B T a b ω < ∞ ∧
      iidRealLILSuccessiveExit B T a b ω =
        T ω + iidRealLILIntervalExit (iidRealLILShiftedAfterStop B T) (a ω) (b ω) ω ∧
      B (iidRealLILSuccessiveExit B T a b ω).toNNReal ω - B (T ω).toNNReal ω =
        iidRealLILShiftedAfterStop B T
          (iidRealLILIntervalExit (iidRealLILShiftedAfterStop B T) (a ω) (b ω) ω).toNNReal ω := by
  have hh := iidRealLIL_stopped_Brownian P F B hB hm hFB T hT hf
  have hD : IsBrownianReal (iidRealLILShiftedAfterStop B T) P := hh.2.1
  have hmD (t : ℝ≥0) : Measurable (iidRealLILShiftedAfterStop B T t) :=
    (measurable_pi_apply t).comp hh.1
  filter_upwards [hB.cont, hf, brownianLevelHittingTime_finite_ae hD hmD] with ω hc hfω hω
  have he := iidRealLIL_successive_interval_shift B T a b ω hc hfω.ne
    (fun r => (hω r).1.ne)
  have hη : iidRealLILIntervalExit (iidRealLILShiftedAfterStop B T) (a ω) (b ω) ω < ∞ :=
    lt_of_le_of_lt (min_le_left _ _) (hω (-(a ω : ℝ))).1
  refine ⟨?_, he, ?_⟩
  · rw [he]
    exact ENNReal.add_lt_top.mpr ⟨hfω, hη⟩
  · rw [he, ENNReal.toNNReal_add hfω.ne hη.ne]
    simp only [iidRealLILShiftedAfterStop, scalarBrownianStoppedShift,
      sourceBrownianStoppedShift, sourceBrownianStoppedFuture, sourceBrownianStoppedValue,
      ite_eq_right hfω.ne, add_zero]
    rfl

end ProSto.Basics
