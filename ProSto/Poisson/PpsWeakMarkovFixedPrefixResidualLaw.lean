import ProSto.Poisson.PpsWeakMarkovResidualArrivalEvent

/-!
# Residual future law after a fixed finite prefix

Source: `ch-poisson.tex:554–571`. The proof fixes
`E₁=e₁,…,E_m=e_m`, writes `T_m=e₁+⋯+e_m`, and conditions the next wait on
`E_{m+1}>s-T_m`. This module makes that fixed-prefix substitution explicit
for a finite vector of future waits and its arrival event.

The prefix remains a deterministic parameter here. Integrating these laws
over the random prefix conditional on `N_s=m`, and identifying the resulting
independence with the natural filtration, remain separate steps.
-/

open MeasureTheory ProbabilityTheory Set

namespace ProSto.Poisson

/-- The source arrival time determined by a fixed vector of the first `m`
interarrival durations. -/
def ppsFixedPrefixTime {m : ℕ} (pre : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, pre i

/-- After fixing the first `m` waits, conditioning the next wait on the
source event `E_{m+1}>s-T_m` and shifting it by `s-T_m` restores the iid
exponential law of every finite collection of future waits. -/
theorem pps_conditional_future_vector_law_given_fixed_prefix
    (rate s : ℝ) {m : ℕ} (pre : Fin m → ℝ)
    (hrate : 0 < rate) (hTm : ppsFixedPrefixTime pre ≤ s) (n : ℕ) :
    (ProbabilityTheory.cond
      (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {x | x 0 ∈ Ioi (s - ppsFixedPrefixTime pre)}).map
      (ppsShiftResidualVector (n := n) (s - ppsFixedPrefixTime pre)) =
      Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate) := by
  have hElapsed : 0 ≤ s - ppsFixedPrefixTime pre := by
    have hTm' : (∑ i : Fin m, pre i) ≤ s := by
      simpa [ppsFixedPrefixTime] using hTm
    change 0 ≤ s - ∑ i : Fin m, pre i
    exact sub_nonneg.mpr hTm'
  exact cond_expProduct_shifted_finite_residual_law
    rate (s - ppsFixedPrefixTime pre) hrate hElapsed n

/-- In terms of the source-indexed finite arrival time, the future counting
event by duration `t` has the same conditional probability as under a fresh
iid exponential vector after fixing the prefix. -/
theorem pps_conditional_future_arrival_event_given_fixed_prefix
    (rate s t : ℝ) {m : ℕ} (pre : Fin m → ℝ)
    (hrate : 0 < rate) (hTm : ppsFixedPrefixTime pre ≤ s) (n : ℕ) :
    ProbabilityTheory.cond
      (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {x | x 0 ∈ Ioi (s - ppsFixedPrefixTime pre)}
      (ppsShiftResidualVector (n := n) (s - ppsFixedPrefixTime pre) ⁻¹'
        {x | ppsArrivalTime (ppsFiniteWaitSequence x) (n + 1) ≤ t}) =
    (Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.expMeasure rate))
      {x | ppsArrivalTime (ppsFiniteWaitSequence x) (n + 1) ≤ t} := by
  simpa [ppsFixedPrefixTime] using
    (pps_conditional_shifted_finite_arrivalTime_event
      rate (s - ∑ i : Fin m, pre i) t hrate
      (by
        have hsum : (∑ i : Fin m, pre i) ≤ s := by
          simpa [ppsFixedPrefixTime] using hTm
        linarith) n)

end ProSto.Poisson
