import ProSto.Basics.StableLevyOriginalSmallJumpIncrements
import ProSto.Basics.StableLevyRareJumpProbabilities
import ProSto.Basics.StableDomainOfAttractionContinuousCentering
import ProSto.Basics.StableLevyOriginalWalkCadlag

/-! Actual large increments and bounded canonical compensation on the
original iid space. The large increment need not be integrable; only its
bounded compensation is integrated. All definitions include row zero. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyOriginalLargeTransform (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ → ℝ :=
  (stableLevyLargeJumpEvent (a n) ε).indicator (fun x => x/a n)

def stableLevyOriginalLargeCompensation (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ → ℝ :=
  (stableLevyLargeJumpEvent (a n) ε).indicator (fun x => stableLevyContinuousTruncation (x/a n))

def stableLevyOriginalLargeMean (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) : ℝ :=
  ∫ x,stableLevyOriginalLargeCompensation a ε n x ∂μ

def stableLevyOriginalLargeWalk {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range (ProSto.Brownian.donskerFloorClock n t),stableLevyOriginalLargeTransform a ε n (X k ω))-
    (ProSto.Brownian.donskerFloorClock n t : ℝ)*stableLevyOriginalLargeMean μ a ε n

theorem stableLevyOriginalLargeTransform_measurable (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    Measurable (stableLevyOriginalLargeTransform a ε n) :=
  (measurable_id.div_const _).indicator (stableLevyLargeJumpEvent_measurable _ _)

theorem stableLevyOriginalLargeCompensation_measurable (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    Measurable (stableLevyOriginalLargeCompensation a ε n) :=
  (stableLevyContinuousTruncation_continuous.measurable.comp (measurable_id.div_const _)).indicator (stableLevyLargeJumpEvent_measurable _ _)

theorem stableLevyOriginalLargeCompensation_abs_le_one (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (x : ℝ) :
    |stableLevyOriginalLargeCompensation a ε n x| ≤ 1 := by
  have hh : ‖stableLevyOriginalLargeCompensation a ε n x‖ ≤ ‖stableLevyContinuousTruncation (x/a n)‖ := norm_indicator_le_norm_self _ _
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hh
  exact hh.trans (stableLevyContinuousTruncation_abs_le_one _)

theorem stableLevyOriginalLargeCompensation_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) : Integrable (stableLevyOriginalLargeCompensation a ε n) μ :=
  (integrable_const (1 : ℝ)).mono' (stableLevyOriginalLargeCompensation_measurable a ε n).aestronglyMeasurable
    (Eventually.of_forall (stableLevyOriginalLargeCompensation_abs_le_one a ε n))

theorem stableLevyOriginalLargeWalk_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (t : ℝ≥0) :
    Measurable (stableLevyOriginalLargeWalk X μ a ε n t) :=
  (Finset.measurable_sum _ (fun k _ => (stableLevyOriginalLargeTransform_measurable a ε n).comp (hm k))).sub_const _

theorem stableLevyOriginalLargeWalk_isCadlag {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (ω : Ω) : IsCadlag (fun t => stableLevyOriginalLargeWalk X μ a ε n t ω) :=
  stableLevy_floor_step_isCadlag (fun m => (∑ k ∈ Finset.range m,stableLevyOriginalLargeTransform a ε n (X k ω))-
    (m : ℝ)*stableLevyOriginalLargeMean μ a ε n) n

theorem stableLevyOriginalLargeWalk_zero_row {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (t : ℝ≥0) (ω : Ω) : stableLevyOriginalLargeWalk X μ a ε 0 t ω = 0 := by
  simp [stableLevyOriginalLargeWalk,ProSto.Brownian.donskerFloorClock]

end ProSto.Basics
