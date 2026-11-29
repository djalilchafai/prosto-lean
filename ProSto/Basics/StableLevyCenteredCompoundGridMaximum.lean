import ProSto.Basics.StableLevyCenteredCompoundGrid
import ProSto.Brownian.MBSLLNGridDoobBound

/-! A genuine finite-grid L2 maximum estimate for the centered bounded-band
compound process. This is a derived bound for the actual clock and marks. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson ProSto.Brownian

theorem stableLevyCenteredCompoundPath_grid_maximum_second (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (b : ℝ≥0) (hb : ∀ᵐ x : ℝ ∂μ, |x| ≤ (b : ℝ))
    (t : ℕ → ℝ≥0) (ht : Monotone t) (ht0 : t 0 = 0) (N : ℕ) :
    (∫ ω : StableLevyCompoundPathSample,
      (ProSto.Martingales.doobFiniteMaximum (fun j ω => |stableLevyCenteredCompoundPath μ rate ω (t (j+1))|) N ω)^2
      ∂stableLevyCompoundPathInput μ rate) ≤
      4*(rate*(t (N+1) : ℝ)*(∫ x : ℝ,x^2 ∂μ)) := by
  haveI := stableLevyCompoundPathInput_probability μ rate hr
  let Q := stableLevyCompoundPathInput μ rate
  let d : ℕ → StableLevyCompoundPathSample → ℝ := fun j ω =>
    stableLevyCenteredCompoundPath μ rate ω (t (j+1))-stableLevyCenteredCompoundPath μ rate ω (t j)
  have hdMeas (j : ℕ) : Measurable (d j) :=
    (stableLevyCenteredCompoundPath_measurable μ rate _).sub (stableLevyCenteredCompoundPath_measurable μ rate _)
  have hdLp (j : ℕ) : MemLp (d j) 2 Q :=
    (stableLevyCenteredCompoundPath_memLp μ rate hr b hb _).sub
      (stableLevyCenteredCompoundPath_memLp μ rate hr b hb _)
  have hdInt (j : ℕ) : Integrable (d j) Q := (hdLp j).integrable (by norm_num)
  have hdMean (j : ℕ) : (∫ ω,d j ω ∂Q) = 0 := by
    change (∫ ω,stableLevyCenteredCompoundPath μ rate ω (t (j+1))-
      stableLevyCenteredCompoundPath μ rate ω (t j) ∂Q) = 0
    rw [integral_sub ((stableLevyCenteredCompoundPath_memLp μ rate hr b hb _).integrable (by norm_num))
        ((stableLevyCenteredCompoundPath_memLp μ rate hr b hb _).integrable (by norm_num)),
      stableLevyCenteredCompoundPath_mean μ rate hr b hb,stableLevyCenteredCompoundPath_mean μ rate hr b hb,sub_self]
  have hi : iIndepFun d Q := stableLevyCenteredCompoundPath_grid_increments_independent μ rate hr t ht
  have hM := centered_independent_increments_partial_sum_martingale Q d (fun j => (hdMeas j).stronglyMeasurable) hi hdInt hdMean
  have he (j : ℕ) : centeredIncrementPartialSum d j = fun ω => stableLevyCenteredCompoundPath μ rate ω (t (j+1)) :=
    stableLevyCenteredCompoundPath_grid_partial_sum μ rate t ht0 j
  have hEnd : Integrable (fun ω => (centeredIncrementPartialSum d N ω)^2) Q := by
    rw [he N]
    exact (memLp_two_iff_integrable_sq (stableLevyCenteredCompoundPath_measurable μ rate _).aestronglyMeasurable).mp
      (stableLevyCenteredCompoundPath_memLp μ rate hr b hb _)
  have hd := finite_grid_doob_l2_bound Q _ _ hM N hEnd
  simp_rw [he] at hd
  rw [show (∫ ω, (stableLevyCenteredCompoundPath μ rate ω (t (N+1)))^2 ∂Q) =
      rate*(t (N+1) : ℝ)*(∫ x : ℝ,x^2 ∂μ) from
    stableLevyCompoundPath_centered_second_bounded_marks μ rate hr b hb _] at hd
  exact hd

end ProSto.Basics
