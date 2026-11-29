import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.BrownianMotion.Basic

/-!
# Finite-grid martingales for the continuous Doob step

Source: `ch-brownien.tex`, proof of `MBSLLN`, lines 860–864. The source invokes
the continuous-time Doob inequality. To formalize that same Doob step from
finite horizons, this module provides its discrete grid martingale: partial
sums of centered independent increments are a martingale for their natural
filtration. The Brownian specialization below derives independence,
integrability, and zero means from `IsPreBrownianReal`; path measurability
remains an explicit interface. No Kolmogorov inequality or alternative proof
of the SLLN is used.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option linter.style.haveILetI false

namespace ProSto.Brownian

/-- Partial sums through index `n`, so the natural filtration at `n` contains
exactly the increments used by this value. -/
def centeredIncrementPartialSum {Ω : Type*} (d : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  ∑ i ∈ Finset.range (n + 1), d i

/-- The partial sums of centered independent real increments form a
martingale for the natural filtration.  This is the discrete-grid martingale
used before Doob's finite maximal inequality. -/
theorem centered_independent_increments_partial_sum_martingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (d : ℕ → Ω → ℝ)
    (hdStrong : ∀ n, StronglyMeasurable (d n))
    (hdIndep : iIndepFun d μ)
    (hdIntegrable : ∀ n, Integrable (d n) μ)
    (hdMeanZero : ∀ n, ∫ ω, d n ω ∂μ = 0) :
    Martingale (centeredIncrementPartialSum d)
      (Filtration.natural d hdStrong) μ := by
  let ℱ := Filtration.natural d hdStrong
  have hAdapted : StronglyAdapted ℱ (centeredIncrementPartialSum d) := by
    intro n
    unfold centeredIncrementPartialSum
    apply Finset.stronglyMeasurable_sum (Finset.range (n + 1))
    intro i hi
    have hle : MeasurableSpace.comap (d i) inferInstance ≤ ℱ n := by
      change MeasurableSpace.comap (d i) inferInstance ≤
        ⨆ j ≤ n, MeasurableSpace.comap (d j) inferInstance
      exact le_iSup_of_le i <| le_iSup_of_le (Nat.le_of_lt_succ
        (Finset.mem_range.mp hi)) le_rfl
    exact (comap_measurable (d i)).stronglyMeasurable.mono hle
  have hIntegrable : ∀ n, Integrable (centeredIncrementPartialSum d n) μ := by
    intro n
    unfold centeredIncrementPartialSum
    have hPoint : Integrable
        (fun ω => ∑ i ∈ Finset.range (n + 1), d i ω) μ :=
      integrable_finsetSum (Finset.range (n + 1)) (fun i _ => hdIntegrable i)
    have hEq : (∑ i ∈ Finset.range (n + 1), d i) =
        fun ω => ∑ i ∈ Finset.range (n + 1), d i ω := by
      funext ω
      simp [Finset.sum_apply]
    rw [hEq]
    exact hPoint
  have hOneStep (n : ℕ) :
      μ[centeredIncrementPartialSum d (n + 1) | ℱ n] =ᵐ[μ]
        centeredIncrementPartialSum d n := by
    have hExpand : centeredIncrementPartialSum d (n + 1) =
        centeredIncrementPartialSum d n + d (n + 1) := by
      funext ω
      simp [centeredIncrementPartialSum, Finset.sum_apply, Finset.sum_range_succ]
    rw [hExpand]
    have hLast := iIndepFun.condExp_natural_ae_eq_of_lt hdStrong hdIndep
      (Nat.lt_succ_self n)
    have hLastZero : μ[d (n + 1) | ℱ n] =ᵐ[μ] fun _ => 0 := by
      simpa [ℱ, hdMeanZero (n + 1)] using hLast
    have hPast := condExp_of_stronglyMeasurable (ℱ.le n) (hAdapted n)
      (hIntegrable n)
    calc
      μ[centeredIncrementPartialSum d n + d (n + 1) | ℱ n] =ᵐ[μ]
          μ[centeredIncrementPartialSum d n | ℱ n] + μ[d (n + 1) | ℱ n] :=
        condExp_add (hIntegrable n) (hdIntegrable (n + 1)) (ℱ n)
      _ =ᵐ[μ] centeredIncrementPartialSum d n + 0 := by
        filter_upwards [hLastZero] with ω hω
        simp [hPast, hω]
      _ =ᵐ[μ] centeredIncrementPartialSum d n := by
        filter_upwards with ω
        simp
  exact martingale_nat hAdapted hIntegrable (fun n => (hOneStep n).symm)

/-- Specialization of the grid lemma to a monotone sequence of Brownian times.
The path-valued measurability interface is explicit because
`IsPreBrownianReal` only provides coordinatewise a.e. measurability. -/
theorem brownian_grid_increment_sums_martingale
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    (t : ℕ → ℝ≥0) (ht : Monotone t)
    (hPathMeas : Measurable (fun ω (s : ℝ≥0) => B s ω)) :
    Martingale
      (centeredIncrementPartialSum (fun n ω => B (t (n + 1)) ω - B (t n) ω))
      (Filtration.natural
        (fun n ω => B (t (n + 1)) ω - B (t n) ω)
        (fun n => ((measurable_pi_iff.mp hPathMeas (t (n + 1))).sub
          (measurable_pi_iff.mp hPathMeas (t n))).stronglyMeasurable)) μ := by
  haveI : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let d : ℕ → Ω → ℝ := fun n ω => B (t (n + 1)) ω - B (t n) ω
  have hdStrong : ∀ n, StronglyMeasurable (d n) := by
    intro n
    dsimp [d]
    exact ((measurable_pi_iff.mp hPathMeas (t (n + 1))).sub
      (measurable_pi_iff.mp hPathMeas (t n))).stronglyMeasurable
  have hdIndep : iIndepFun d μ := by
    exact hB.hasIndepIncrements.nat ht
  have hdIntegrable : ∀ n, Integrable (d n) μ := by
    intro n
    dsimp [d]
    exact (hB.integrable_eval (t (n + 1))).sub (hB.integrable_eval (t n))
  have hdMeanZero : ∀ n, ∫ ω, d n ω ∂μ = 0 := by
    intro n
    dsimp [d]
    rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
      hB.integral_eval, hB.integral_eval, sub_self]
  simpa [d] using centered_independent_increments_partial_sum_martingale
    μ d hdStrong hdIndep hdIntegrable hdMeanZero

end ProSto.Brownian
