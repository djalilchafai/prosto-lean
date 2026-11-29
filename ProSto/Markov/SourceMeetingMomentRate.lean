import ProSto.Markov.SourceMeetingSupremumProof
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Quantitative mixing from moments of the actual first diagonal hitting time. -/
open MeasureTheory ProSto.Appendices
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Markov
variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable E] [Nonempty E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- An unbounded cost pays infinity on paths that never meet. -/
def extendedMeetingCost (w : ℕ → ℝ≥0∞) : WithTop ℕ → ℝ≥0∞ := WithTop.recTopCoe ⊤ w

theorem meeting_time_moment_mixing_bounds (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E)
    (hk : R.transition = S.transition) (n : ℕ) :
    let P := S.measure.prod R.measure
    let T := independentMeetingTime S R
    let ν₁ := S.measure.map (fun ω => S.trajectory ω 0)
    let ν₂ := R.measure.map (fun ω => R.trajectory ω 0)
    let d := ENNReal.ofReal (sourceTotalVariation (sourceKernelLawMeasure S.transition ν₁ n)
      (sourceKernelLawMeasure S.transition ν₂ n))
    (∀ k : ℕ, 0 < k → d ≤ (∫⁻ ω, (ENat.toENNReal (T ω))^k ∂P) / ((n+1:ℕ):ℝ≥0∞)^k) ∧
    (∀ b : ℝ≥0, 1 < b → d ≤ (∫⁻ ω, extendedMeetingCost (fun j => (b:ℝ≥0∞)^j) (T ω) ∂P)
      / (b:ℝ≥0∞)^(n+1)) := by
  intro P T ν₁ ν₂ d
  let := S.probability
  let := R.probability
  letI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  have mT : Measurable T := (independentMeetingTime_isStoppingTime S R hk).measurable'
  have dist : d ≤ P {ω | (n:WithTop ℕ) < T ω} := by
    have h := ENNReal.ofReal_le_ofReal (original_meeting_supremum_bound S R hk n).2
    simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  have bound (f : WithTop ℕ → ℝ≥0∞) (a : ℝ≥0∞) (ha : a ≠ 0) (hfin : a ≠ ⊤)
      (h : ∀ j, (n:WithTop ℕ) < j → a ≤ f j) :
      d ≤ (∫⁻ ω, f (T ω) ∂P) / a := by
    refine dist.trans ((measure_mono (t := {ω | a ≤ f (T ω)}) fun ω hw => h _ hw).trans ?_)
    exact meas_ge_le_lintegral_div ((measurable_of_countable f).comp mT).aemeasurable ha hfin
  constructor
  · intro k _
    apply bound (fun t => (ENat.toENNReal t)^k) _ (by positivity) (by simp)
    intro j hj
    apply pow_le_pow_left'
    cases j using WithTop.recTopCoe with
    | top => exact le_top
    | coe j =>
      have hj' : n < j := WithTop.coe_lt_coe.mp hj
      change ((n+1 : ℕ) : ℝ≥0∞) ≤ (j : ℝ≥0∞)
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt hj')
  · intro b hb
    apply bound (extendedMeetingCost (fun j => (b:ℝ≥0∞)^j)) _ (by positivity) (by simp)
    intro j hj
    cases j using WithTop.recTopCoe with
    | top => exact le_top
    | coe j =>
      exact pow_le_pow_right₀ (by exact_mod_cast hb.le) (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hj))

end ProSto.Markov
