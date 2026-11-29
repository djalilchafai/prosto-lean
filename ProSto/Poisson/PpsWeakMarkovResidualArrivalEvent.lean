import ProSto.Poisson.PpsWeakMarkovResidualCountingShift
import ProSto.Poisson.PpsWeakMarkovFiniteResidualShift
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Arrival events under the residual-time shift

Source: `ch-poisson.tex:554–571`, where the residual waits construct the
post-observation process. This module translates the partial-sum identity for
those waits into an exact equivalence of arrival events before and after the
time shift.

The result is pathwise and finite-dimensional. It does not construct a
conditional law given the random prefix, nor establish independence from the
natural filtration.
-/

namespace ProSto.Poisson

open MeasureTheory ProbabilityTheory Set

/-- Sum of a finite vector of consecutive waits, used for finite arrival
events of the residual process. -/
def ppsFiniteWaitSum {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    x ⟨k % (n + 1), Nat.mod_lt _ (by omega)⟩

/-- Regard a finite wait vector as an infinite sequence by putting its
coordinate `k` at interarrival index `k+1`. Coordinates beyond this finite
window are set to zero; they do not affect the first `n+1` arrivals. -/
def ppsFiniteWaitSequence {n : ℕ} (x : Fin (n + 1) → ℝ) : ℕ → ℝ := fun j =>
  if hj : 0 < j ∧ j ≤ n + 1 then
    x ⟨(j - 1) % (n + 1), Nat.mod_lt _ (by omega)⟩
  else 0

/-- The vector sum in the finite product law is the corresponding arrival
time in the course's partial-sum convention. -/
theorem ppsFiniteWaitSum_eq_arrivalTime {n : ℕ} (x : Fin (n + 1) → ℝ) :
    ppsFiniteWaitSum x = ppsArrivalTime (ppsFiniteWaitSequence x) (n + 1) := by
  unfold ppsFiniteWaitSum ppsArrivalTime
  apply Finset.sum_congr rfl
  intro k hk
  have hklt : k < n + 1 := Finset.mem_range.mp hk
  have hcond : 0 < k + 1 ∧ k + 1 ≤ n + 1 := by omega
  simp [ppsFiniteWaitSequence, hcond, Nat.mod_eq_of_lt hklt]

/-- After conditioning the first wait to survive a fixed elapsed time and
subtracting that elapsed time, the probability of each finite arrival-sum
event is the ordinary iid exponential probability. This is the finite
path-event consequence of the source's fixed-prefix residual law. -/
theorem pps_conditional_shifted_finite_arrival_sum_event
    (rate r t : ℝ) (hrate : 0 < rate) (hr : 0 ≤ r) (n : ℕ) :
    ProbabilityTheory.cond
      (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {x | x 0 ∈ Ioi r}
      (ppsShiftResidualVector (n := n) r ⁻¹' {x | ppsFiniteWaitSum x ≤ t}) =
    (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {x | ppsFiniteWaitSum x ≤ t} := by
  have hlaw := cond_expProduct_shifted_finite_residual_law
    rate r hrate hr n
  have hmeas : MeasurableSet {x : Fin (n + 1) → ℝ | ppsFiniteWaitSum x ≤ t} := by
    apply measurableSet_le
    · unfold ppsFiniteWaitSum
      fun_prop
    · exact measurable_const
  have hshift : Measurable (ppsShiftResidualVector (n := n) r) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : i = 0
    · subst i
      simp [ppsShiftResidualVector]
      fun_prop
    · simp [ppsShiftResidualVector, hi]
      fun_prop
  have heval := congrArg
    (fun μ : Measure (Fin (n + 1) → ℝ) =>
      μ {x : Fin (n + 1) → ℝ | ppsFiniteWaitSum x ≤ t}) hlaw
  rw [Measure.map_apply hshift hmeas] at heval
  exact heval

/-- The same conditional event identity, now stated in terms of arrival times
of the finite wait sequences. This explicitly connects the finite-vector
conditioning calculation to the source's partial-sum process notation. -/
theorem pps_conditional_shifted_finite_arrivalTime_event
    (rate r t : ℝ) (hrate : 0 < rate) (hr : 0 ≤ r) (n : ℕ) :
    ProbabilityTheory.cond
      (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {x | x 0 ∈ Ioi r}
      (ppsShiftResidualVector (n := n) r ⁻¹'
        {x | ppsArrivalTime (ppsFiniteWaitSequence x) (n + 1) ≤ t}) =
    (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {x | ppsArrivalTime (ppsFiniteWaitSequence x) (n + 1) ≤ t} := by
  let A : Set (Fin (n + 1) → ℝ) :=
    {x | ppsFiniteWaitSum x ≤ t}
  let B : Set (Fin (n + 1) → ℝ) :=
    {x | ppsArrivalTime (ppsFiniteWaitSequence x) (n + 1) ≤ t}
  have hAB : A = B := by
    ext x
    simp [A, B, ppsFiniteWaitSum_eq_arrivalTime]
  have hpre : ppsShiftResidualVector (n := n) r ⁻¹' A =
      ppsShiftResidualVector (n := n) r ⁻¹' B :=
    congrArg (fun S : Set (Fin (n + 1) → ℝ) =>
      ppsShiftResidualVector (n := n) r ⁻¹' S) hAB
  calc
    ProbabilityTheory.cond
        (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
        {x | x 0 ∈ Ioi r}
        (ppsShiftResidualVector (n := n) r ⁻¹' B) =
      ProbabilityTheory.cond
        (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
        {x | x 0 ∈ Ioi r}
        (ppsShiftResidualVector (n := n) r ⁻¹' A) := by rw [← hpre]
    _ = (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)) A :=
      pps_conditional_shifted_finite_arrival_sum_event rate r t hrate hr n
    _ = (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate)) B := by
      rw [hAB]

/-- The `n+1`-st post-observation arrival occurs by `t` exactly when the
original `(m+n+1)`-st arrival occurs by `s+t`. -/
theorem ppsResidualArrival_before_iff
    (E : ℕ → ℝ) (m n : ℕ) (s t : ℝ) :
    ppsArrivalTime (ppsResidualWaits E m s) (n + 1) ≤ t ↔
      ppsArrivalTime E (m + n + 1) ≤ s + t := by
  rw [ppsArrivalTime_residualWaits_succ]
  constructor <;> intro h <;> linarith

/-- The strict version of the same shifted-arrival event equivalence. -/
theorem ppsResidualArrival_after_iff
    (E : ℕ → ℝ) (m n : ℕ) (s t : ℝ) :
    t < ppsArrivalTime (ppsResidualWaits E m s) (n + 1) ↔
      s + t < ppsArrivalTime E (m + n + 1) := by
  rw [ppsArrivalTime_residualWaits_succ]
  constructor <;> intro h <;> linarith

end ProSto.Poisson
