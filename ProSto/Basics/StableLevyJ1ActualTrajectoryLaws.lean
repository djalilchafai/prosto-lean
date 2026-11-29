import ProSto.Basics.StableLevyJ1SeparableMeasurable
import ProSto.Basics.StableLevySeriesTruncationConvergence

/-! Genuine Borel J1 trajectory random variables for the original step
walk, canonical model, actual compound clocks, and constructed series.
Only coordinate measurability is used, via the derived grid theorem.
No trajectory convergence is claimed by defining these actual laws. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyOriginalJ1Trajectory_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) :
    Measurable (stableLevyOriginalJ1Trajectory X μ a n T) :=
  stableLevyJ1Path_measurable_of_coordinates _ (fun t => stableLevyOriginalWalk_measurable X hm μ a n _)

theorem stableLevyCanonicalJ1Trajectory_measurable (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℝ≥0) :
    Measurable (stableLevyCanonicalJ1Trajectory α p hα hα2 hp0 hp1 T) :=
  stableLevyJ1Path_measurable_of_coordinates _ (fun t => stableLevyCanonicalProcess_measurable α p hα hα2 hp0 hp1 _)

theorem stableLevySeriesJ1Trajectory_measurable (α p : ℝ) (hα2 : α < 2) (T : ℝ≥0) :
    Measurable (stableLevySeriesJ1Trajectory α p hα2 T) :=
  stableLevyJ1Path_measurable_of_coordinates _ (fun t => stableLevySeriesProcess_measurable α p hα2 _)

theorem stableLevySeriesTruncationJ1Trajectory_measurable (α p : ℝ) (N : ℕ) (T : ℝ≥0) :
    Measurable (stableLevySeriesTruncationJ1Trajectory α p N T) := by
  apply stableLevyJ1Path_measurable_of_coordinates
  intro t
  exact ((stableLevyLargeJumpProcess_measurable α p (1/2) _).comp measurable_fst).add
    ((stableLevySmallJumpPartialSum_measurable α p N _).comp measurable_snd)

def stableLevyCompoundJ1Trajectory (T : ℝ≥0) (ω : StableLevyCompoundPathSample) : StableLevyJ1Path :=
  ⟨stableLevyCompoundPath ω ∘ stableLevyJ1ScaledTime T,
    stableLevy_isCadlag_scaled_time (stableLevyCompoundPath_isCadlag ω) T⟩

theorem stableLevyCompoundJ1Trajectory_measurable (T : ℝ≥0) : Measurable (stableLevyCompoundJ1Trajectory T) :=
  stableLevyJ1Path_measurable_of_coordinates _ (fun t => stableLevyCompoundPath_measurable _)

def stableLevyOriginalJ1Law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) : Measure StableLevyJ1Path :=
  P.map (stableLevyOriginalJ1Trajectory X μ a n T)

def stableLevySeriesJ1Law (α p : ℝ) (hα2 : α < 2) (T : ℝ≥0) : Measure StableLevyJ1Path :=
  (stableLevySeriesProcessInput α p).map (stableLevySeriesJ1Trajectory α p hα2 T)

theorem stableLevySeriesJ1Law_probability (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℝ≥0) :
    IsProbabilityMeasure (stableLevySeriesJ1Law α p hα2 T) := by
  haveI := stableLevySeriesProcessInput_probability α p hα hp0 hp1
  exact inferInstanceAs (IsProbabilityMeasure ((stableLevySeriesProcessInput α p).map (stableLevySeriesJ1Trajectory α p hα2 T)))

end ProSto.Basics
