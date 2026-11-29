import ProSto.Basics.StableLevyCompoundNatIncrements
import ProSto.Basics.StableLevyCompoundBoundedSecondMoment
import ProSto.Brownian.MBSLLNGridMartingale

/-! The actual compensated bounded-band process on arbitrary increasing
countable grids. All moments and increment independence are derived. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson ProSto.Brownian

def stableLevyCenteredCompoundPath (μ : Measure ℝ) (rate : ℝ)
    (ω : StableLevyCompoundPathSample) (t : ℝ≥0) : ℝ :=
  stableLevyCompoundPath ω t-rate*(t : ℝ)*(∫ x : ℝ,x ∂μ)

theorem stableLevyCenteredCompoundPath_measurable (μ : Measure ℝ) (rate : ℝ) (t : ℝ≥0) :
    Measurable (fun ω => stableLevyCenteredCompoundPath μ rate ω t) :=
  (stableLevyCompoundPath_measurable t).sub_const _

theorem stableLevyCenteredCompoundPath_zero (μ : Measure ℝ) (rate : ℝ) (ω : StableLevyCompoundPathSample) :
    stableLevyCenteredCompoundPath μ rate ω 0 = 0 := by
  simp [stableLevyCenteredCompoundPath,stableLevyCompoundPath_zero]

theorem stableLevyCenteredCompoundPath_memLp (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (b : ℝ≥0) (hb : ∀ᵐ x : ℝ ∂μ, |x| ≤ (b : ℝ)) (t : ℝ≥0) :
    MemLp (fun ω => stableLevyCenteredCompoundPath μ rate ω t) 2 (stableLevyCompoundPathInput μ rate) := by
  haveI := stableLevyCompoundPathInput_probability μ rate hr
  exact (stableLevyCompoundPath_memLp_two_bounded_marks μ rate hr b hb t).sub (memLp_const _)

theorem stableLevyCenteredCompoundPath_mean (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (b : ℝ≥0) (hb : ∀ᵐ x : ℝ ∂μ, |x| ≤ (b : ℝ)) (t : ℝ≥0) :
    (∫ ω,stableLevyCenteredCompoundPath μ rate ω t ∂stableLevyCompoundPathInput μ rate) = 0 := by
  haveI := stableLevyCompoundPathInput_probability μ rate hr
  change (∫ ω,stableLevyCompoundPath ω t-rate*(t : ℝ)*(∫ x : ℝ,x ∂μ) ∂stableLevyCompoundPathInput μ rate) = 0
  rw [integral_sub
    ((stableLevyCompoundPath_memLp_two_bounded_marks μ rate hr b hb t).integrable (by norm_num)) (integrable_const _),
    stableLevyCompoundPath_mean_bounded_marks μ rate hr b hb t,integral_const]
  simp

theorem stableLevyCenteredCompoundPath_grid_increments_independent (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (rate : ℝ) (hr : 0 < rate) (t : ℕ → ℝ≥0) (ht : Monotone t) :
    iIndepFun (fun j : ℕ => fun ω : StableLevyCompoundPathSample =>
      stableLevyCenteredCompoundPath μ rate ω (t (j+1))-stableLevyCenteredCompoundPath μ rate ω (t j))
      (stableLevyCompoundPathInput μ rate) := by
  have hh := (stableLevyCompoundPath_nat_increments_independent μ rate hr t ht).comp
    (fun (j : ℕ) (x : ℝ) => x-rate*((t (j+1) : ℝ)-(t j : ℝ))*(∫ x : ℝ,x ∂μ)) (fun _ => by fun_prop)
  convert hh using 1
  funext j ω
  dsimp only [stableLevyCenteredCompoundPath,Function.comp_def]
  ring

theorem stableLevyCenteredCompoundPath_grid_partial_sum (μ : Measure ℝ) (rate : ℝ)
    (t : ℕ → ℝ≥0) (ht0 : t 0 = 0) (n : ℕ) :
    centeredIncrementPartialSum (fun j ω => stableLevyCenteredCompoundPath μ rate ω (t (j+1))-
      stableLevyCenteredCompoundPath μ rate ω (t j)) n =
      fun ω => stableLevyCenteredCompoundPath μ rate ω (t (n+1)) := by
  have hs (k : ℕ) (ω : StableLevyCompoundPathSample) :
      (∑ j ∈ Finset.range k,(stableLevyCenteredCompoundPath μ rate ω (t (j+1))-
        stableLevyCenteredCompoundPath μ rate ω (t j))) =
      stableLevyCenteredCompoundPath μ rate ω (t k)-stableLevyCenteredCompoundPath μ rate ω (t 0) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  funext ω
  simpa only [centeredIncrementPartialSum,Finset.sum_apply,ht0,stableLevyCenteredCompoundPath_zero,sub_zero] using hs (n+1) ω

end ProSto.Basics
