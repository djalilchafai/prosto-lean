import ProSto.Basics.StableLevyOriginalPoissonizationInput
import ProSto.Basics.StableLevyOriginalThinnedDriftedCompoundLaw
import ProSto.Basics.StableLevyOriginalLargeJumpCentering

/-! Actual original-array Poissonized large-jump paths on the independently
augmented original space. Row zero is the zero path, the independent
clock rate is max(1,n), and positive rows retain every original mark. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

def stableLevyOriginalPoissonizationRate (n : ℕ) : ℝ := (max 1 n : ℕ)

theorem stableLevyOriginalPoissonizationRate_positive (n : ℕ) : 0 < stableLevyOriginalPoissonizationRate n :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (le_max_left _ _))

theorem stableLevyOriginalPoissonizationRate_eq (n : ℕ) (hn : 0 < n) :
    stableLevyOriginalPoissonizationRate n = (n : ℝ) := by
  rw [stableLevyOriginalPoissonizationRate,max_eq_right hn]

def stableLevyOriginalPoissonizedLargeJ1Trajectory {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (T : ℝ≥0) (ω : SourcePoissonGoodClock × Ω) : StableLevyJ1Path :=
  if n = 0 then stableLevyCompoundJ1Trajectory 0 (stableLevyOriginalPoissonizationMap X a ε n ω)
  else stableLevyCompoundDriftedJ1Trajectory ((n : ℝ)*stableLevyOriginalLargeMean μ a ε n) T
    (stableLevyOriginalPoissonizationMap X a ε n ω)

theorem stableLevyOriginalPoissonizedLargeJ1Trajectory_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k)) (μ : Measure ℝ)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (T : ℝ≥0) :
    Measurable (stableLevyOriginalPoissonizedLargeJ1Trajectory X μ a ε n T) := by
  have hF : Measurable (stableLevyOriginalPoissonizationMap X a ε n) :=
    measurable_fst.prodMk ((stableLevyOriginalLargeMarkArray_measurable X hm a ε n).comp measurable_snd)
  change Measurable (fun ω => if n = 0 then stableLevyCompoundJ1Trajectory 0 (stableLevyOriginalPoissonizationMap X a ε n ω)
    else stableLevyCompoundDriftedJ1Trajectory ((n : ℝ)*stableLevyOriginalLargeMean μ a ε n) T
      (stableLevyOriginalPoissonizationMap X a ε n ω))
  by_cases hn : n = 0
  · simp only [ite_eq_left hn]
    exact (stableLevyCompoundJ1Trajectory_measurable 0).comp hF
  · simp only [ite_eq_right hn]
    exact (stableLevyCompoundDriftedJ1Trajectory_measurable _ T).comp hF

theorem stableLevyOriginalPoissonizedLargeJ1Trajectory_apply {Ω : Type*}
    (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ)
    (n : ℕ) (hn : 0 < n) (T : ℝ≥0) (ω : SourcePoissonGoodClock × Ω) (t : StableLevyJ1Time) :
    (stableLevyOriginalPoissonizedLargeJ1Trajectory X μ a ε n T ω).val t =
      (∑ j ∈ Finset.range (sourcePoissonCount ω.1.val (stableLevyJ1ScaledTime T t)),
        stableLevyOriginalLargeTransform a ε n (X j ω.2))-
      (n : ℝ)*(stableLevyJ1ScaledTime T t : ℝ)*stableLevyOriginalLargeMean μ a ε n := by
  rw [stableLevyOriginalPoissonizedLargeJ1Trajectory,ite_eq_right hn.ne',stableLevyCompoundDriftedJ1Trajectory_apply]
  change (∑ j ∈ Finset.range (sourcePoissonCount ω.1.val (stableLevyJ1ScaledTime T t)),
    stableLevyOriginalLargeTransform a ε n (X j ω.2))-
      ((n : ℝ)*stableLevyOriginalLargeMean μ a ε n)*(stableLevyJ1ScaledTime T t : ℝ) = _
  ring

theorem stableLevyOriginalPoissonizedLargeJ1Trajectory_zero_row {Ω : Type*}
    (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (T : ℝ≥0)
    (ω : SourcePoissonGoodClock × Ω) (t : StableLevyJ1Time) :
    (stableLevyOriginalPoissonizedLargeJ1Trajectory X μ a ε 0 T ω).val t = 0 := by
  simp only [stableLevyOriginalPoissonizedLargeJ1Trajectory,ite_eq_left rfl]
  change stableLevyCompoundPath (stableLevyOriginalPoissonizationMap X a ε 0 ω) (stableLevyJ1ScaledTime 0 t) = 0
  have ht : stableLevyJ1ScaledTime 0 t = 0 := by apply NNReal.eq;change (0 : ℝ)*(t : ℝ) = 0;ring
  rw [ht,stableLevyCompoundPath_zero]

end ProSto.Basics
