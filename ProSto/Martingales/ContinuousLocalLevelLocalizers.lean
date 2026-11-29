import ProSto.Martingales.ContinuousLocalLevelHittingBounds
import ProSto.Martingales.ContinuousLocalRawStoppedLocal
import ProSto.Martingales.ContinuousLocalBoundedMartingale
import ProSto.Brownian.BrownianCompletedLevelHitting

/-! Actual bounded localizers are derived from the positive integer level
hits of an arbitrary continuous local martingale starting at zero. Completion
is explicit in this auxiliary stage; the original-space completion transport
is supplied separately. No desired bound or stopping-time contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

def continuousLocal_levelTime (M : ℝ≥0 → Ω → ℝ) (n : ℕ) : Ω → WithTop ℝ≥0 :=
  brownianLevelHittingTime (fun t ω => |M t ω|) ((n : ℝ)+1)

lemma continuousLocal_levelTime_stopping
    (hcomplete : BrownianCompleteFiltration P F)
    (hM : IsSourceContinuousLocalMartingale F P M)
    (hc : ∀ ω, Continuous (fun t => M t ω)) (n : ℕ) :
    IsStoppingTime F (continuousLocal_levelTime M n) := by
  exact brownianLevelHittingTime_isStoppingTime P F hcomplete _
    (fun t => by
      letI : MeasurableSpace Ω := F t
      exact (hM.1 t).measurable.abs)
    (Eventually.of_forall (fun ω => (hc ω).abs)) _

/-- The actual level times increase and eventually dominate every finite time,
including paths whose level is never reached. -/
def continuousLocal_levelLocalizers
    (hcomplete : BrownianCompleteFiltration P F)
    (hM : IsSourceContinuousLocalMartingale F P M)
    (hc : ∀ ω, Continuous (fun t => M t ω)) (h0 : ∀ ω, M 0 ω=0) :
    SourceContinuousLocalizingSequence F P where
  time := continuousLocal_levelTime M
  stopping := continuousLocal_levelTime_stopping hcomplete hM hc
  monotone_ae := Eventually.of_forall (fun ω n m hnm =>
    continuousLocal_level_hit_mono (fun t ω => |M t ω|) ω (hc ω).abs
      (by rw [h0 ω,abs_zero]) _ _ (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1))
  diverges_ae := Eventually.of_forall (fun ω T =>
    continuousLocal_level_times_escape (fun t ω => |M t ω|) ω (hc ω).abs T)

lemma continuousLocal_level_stopped_bound
    (hc : ∀ ω, Continuous (fun t => M t ω)) (h0 : ∀ ω, M 0 ω=0)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    |stoppedProcess M (continuousLocal_levelTime M n) t ω| ≤ (n : ℝ)+1 := by
  rw [continuousLocal_stopped_cap_value M (continuousLocal_levelTime M n) t ω]
  apply continuousLocal_level_before_bound (fun t ω => |M t ω|) ω (hc ω).abs
    (by rw [h0 ω,abs_zero]) _ (by positivity)
  have hne : min (continuousLocal_levelTime M n ω) (t : ℝ≥0∞) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
  erw [ENNReal.coe_toNNReal hne]
  exact min_le_left _ _

/-- Every actual level-stopped process is a bounded true martingale, not merely
an assumed localizer. The raw-continuity and null-set completion hypotheses
belong to the auxiliary version and are discharged by the transport stage. -/
theorem continuousLocal_level_stopped_martingale
    (hcomplete : BrownianCompleteFiltration P F)
    (hM : IsSourceContinuousLocalMartingale F P M)
    (hc : ∀ ω, Continuous (fun t => M t ω)) (h0 : ∀ ω, M 0 ω=0) (n : ℕ) :
    Martingale (stoppedProcess M (continuousLocal_levelTime M n)) F P := by
  apply continuousLocal_bounded_isMartingale
    (continuousLocal_raw_stopped_isLocal hM hc _ (continuousLocal_levelTime_stopping hcomplete hM hc n))
    ((n : ℝ)+1)
  exact Eventually.of_forall (fun ω t => continuousLocal_level_stopped_bound hc h0 n t ω)

end
end ProSto.Martingales
