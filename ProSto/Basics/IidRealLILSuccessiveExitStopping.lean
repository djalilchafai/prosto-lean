import ProSto.Basics.IidRealLILStoppedAdapted
import ProSto.Basics.IidRealLILRandomLevelExit

/-! Actual successor exits on a single Brownian path. Subtracting the
stopped path gives zero before the current stop and the genuine Brownian
displacement afterward. The maximum with the current stop handles level
zero correctly. Adaptation, continuity and the stopping property are derived.
Identification with the elapsed shifted-path exit follows separately.
-/

open MeasureTheory ProbabilityTheory Set Filter ProSto.Brownian
open scoped NNReal ENNReal Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILAfterStopDisplacement {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (T : Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) : ℝ :=
  B t ω - iidRealLILStoppedAt B T t ω

def iidRealLILSuccessiveExit {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (T : Ω → ℝ≥0∞) (a b : Ω → ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  max (T ω) (iidRealLILIntervalExit (iidRealLILAfterStopDisplacement B T) (a ω) (b ω) ω)

theorem iidRealLILAfterStopDisplacement_adapted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (hF : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable[F t] (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (t : ℝ≥0) :
    Measurable[F t] (iidRealLILAfterStopDisplacement B T t) :=
  (hm t).sub (iidRealLILStoppedAt_adapted P F hF B hm hc T hT t)

theorem iidRealLILAfterStopDisplacement_continuous {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0∞) (ω : Ω)
    (hc : Continuous (fun t => B t ω)) :
    Continuous (fun t => iidRealLILAfterStopDisplacement B T t ω) :=
  hc.sub (iidRealLILStoppedAt_continuous B T ω hc)

theorem iidRealLILAfterStopDisplacement_before {Ω : Type*}
    (B : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0∞) (ω : Ω)
    (t : ℝ≥0) (ht : (t : ℝ≥0∞) ≤ T ω) :
    iidRealLILAfterStopDisplacement B T t ω = 0 := by
  simp only [iidRealLILAfterStopDisplacement, iidRealLILStoppedAt, min_eq_right ht,
    ENNReal.toNNReal_coe, sub_self]

theorem iidRealLILSuccessiveExit_isStoppingTime {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (hF : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable[F t] (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T)
    (a b : Ω → ℝ≥0) (ha : Measurable[F 0] a) (hb : Measurable[F 0] b) :
    IsStoppingTime F (iidRealLILSuccessiveExit B T a b) := by
  have hC := iidRealLIL_random_interval_isStoppingTime P F hF
    (iidRealLILAfterStopDisplacement B T)
    (iidRealLILAfterStopDisplacement_adapted P F hF B hm hc T hT)
    (hc.mono fun ω hω => iidRealLILAfterStopDisplacement_continuous B T ω hω)
    a b ha hb
  exact hT.max hC

theorem iidRealLILSuccessiveExit_ge {Ω : Type*} (B : ℝ≥0 → Ω → ℝ)
    (T : Ω → ℝ≥0∞) (a b : Ω → ℝ≥0) (ω : Ω) :
    T ω ≤ iidRealLILSuccessiveExit B T a b ω := le_max_left _ _

end ProSto.Basics
