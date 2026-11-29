import ProSto.Poisson.PpsWeakMarkovFiniteResidualProduct
import ProSto.Poisson.ExponentialMeasureMemoryless
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Fixed-prefix residual waits have the original finite iid law

Source: `ch-poisson.tex:559–571`. After fixing the first `m` waits, the
elapsed time `r=s-T_m` is fixed. Conditioning the next wait on survival beyond
`r` and subtracting `r` restores its exponential law by memorylessness;
later waits are unchanged. The theorem below proves this statement for every
finite vector of future waits, using the finite product factorization and
Mathlib's coordinatewise map theorem.

This is still conditional on a fixed prefix and fixed elapsed time. It does
not identify this kernel with a regular conditional law given the random
prefix or the natural filtration.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

/-- Subtract the observed elapsed time from the first coordinate, leaving
later interarrival times unchanged. -/
def ppsShiftResidualVector (r : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ := fun i => if i = 0 then x i - r else x i

/-- Given a fixed elapsed time `r`, the residual first wait and any finite
collection of later waits have the iid exponential product law. -/
theorem pps_conditional_finite_residual_vector_law
    (rate r : ℝ) (hrate : 0 < rate) (hr : 0 ≤ r) (n : ℕ) :
    (ppsSurvivalConditionedWaitProduct rate r n).map
      (ppsShiftResidualVector r) =
      Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate) := by
  classical
  let ν : Fin (n + 1) → Measure ℝ := ppsSurvivalConditionedWaitLaws rate r n
  letI : IsProbabilityMeasure (ProbabilityTheory.expMeasure rate) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hrate
  have hzero (i : Fin (n + 1)) :
      (ν i).map (fun x : ℝ => if i = 0 then x - r else x) =
        ProbabilityTheory.expMeasure rate := by
    by_cases hi : i = 0
    · subst i
      simpa [ν, ppsSurvivalConditionedWaitLaws] using
        ProSto.Poisson.ExponentialMeasureMemoryless.expMeasure_is_memoryless
          rate hrate r hr
    · simp [ν, ppsSurvivalConditionedWaitLaws, hi]
  have hmap (i : Fin (n + 1)) : AEMeasurable
      (fun x : ℝ => if i = 0 then x - r else x) (ν i) := by
    by_cases hi : i = 0 <;> simp [hi] <;> fun_prop
  have hsigma : ∀ i, SigmaFinite ((ν i).map
      (fun x : ℝ => if i = 0 then x - r else x)) := by
    intro i
    rw [hzero i]
    infer_instance
  letI : ∀ i, SigmaFinite ((ν i).map
      (fun x : ℝ => if i = 0 then x - r else x)) := hsigma
  change (Measure.pi ν).map
      (fun (x : Fin (n + 1) → ℝ) => fun (i : Fin (n + 1)) =>
        if i = 0 then x i - r else x i) =
    Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)
  rw [Measure.pi_map_pi (fun i => hmap i)]
  have hcoord : (fun i : Fin (n + 1) =>
      (ν i).map (fun x : ℝ => if i = 0 then x - r else x)) =
      fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate := by
    funext i
    exact hzero i
  rw [hcoord]

/-- Source-facing form: in a finite iid vector, conditioning the next wait to
survive for the fixed elapsed duration and shifting it by that duration leaves
the whole future vector iid exponential. -/
theorem cond_expProduct_shifted_finite_residual_law
    (rate r : ℝ) (hrate : 0 < rate) (hr : 0 ≤ r) (n : ℕ) :
    (ProbabilityTheory.cond
      (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {x | x 0 ∈ Ioi r}).map (ppsShiftResidualVector r) =
      Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate) := by
  rw [cond_expProduct_eq_survivalConditionedProduct rate r hrate hr n]
  exact pps_conditional_finite_residual_vector_law rate r hrate hr n

end ProSto.Poisson
