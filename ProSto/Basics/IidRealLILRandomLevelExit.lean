import ProSto.Basics.IidRealLILIntervalExit

/-! Actual first hits of random levels known at time zero. The stopping
property is derived from the path extrema event, including level zero and
the empty-hit-set/infinity branch; no random-exit stopping contract is an
input. This will be applied on the auxiliary Brownian/product space.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_random_level_isStoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (hF : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable[F t] (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (A : Ω → ℝ) (hA : Measurable[F 0] A) :
    IsStoppingTime F (fun ω => brownianLevelHittingTime B (A ω) ω) := by
  intro t
  apply brownian_completed_event_of_ae P F hF t
    (E := {ω | pathInfimum (B := B) t ω ≤ A ω ∧ A ω ≤ pathSupremum (B := B) t ω})
  · have hlo := brownian_pathInfimum_adapted P F hF B hm hc t
    have hhi := brownian_pathSupremum_adapted P F hF B hm hc t
    have hAt : Measurable[F t] A := hA.mono (F.mono (show (0 : ℝ≥0) ≤ t from zero_le)) le_rfl
    letI : MeasurableSpace Ω := F t
    exact (measurableSet_le hlo hAt).inter (measurableSet_le hAt hhi)
  · filter_upwards [hc] with ω hω
    exact propext (brownianLevelHittingTime_le_iff_inf_sup B (A ω) ω t hω)

theorem iidRealLIL_random_interval_isStoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (hF : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable[F t] (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (a b : Ω → ℝ≥0) (ha : Measurable[F 0] a) (hb : Measurable[F 0] b) :
    IsStoppingTime F (fun ω => iidRealLILIntervalExit B (a ω) (b ω) ω) := by
  exact (iidRealLIL_random_level_isStoppingTime P F hF B hm hc
    (fun ω => -(a ω : ℝ)) (ha.coe_nnreal_real.neg)).min
      (iidRealLIL_random_level_isStoppingTime P F hF B hm hc
        (fun ω => (b ω : ℝ)) hb.coe_nnreal_real)

theorem iidRealLIL_random_interval_finite {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (a b : Ω → ℝ≥0) :
    ∀ᵐ ω ∂P, iidRealLILIntervalExit B (a ω) (b ω) ω < ∞ := by
  filter_upwards [brownianLevelHittingTime_finite_ae hB hm] with ω hω
  exact lt_of_le_of_lt (min_le_left _ _) (hω (-(a ω : ℝ))).1

end ProSto.Basics
