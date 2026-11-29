import ProSto.Poisson.PpsWeakMarkovArrivalCounting

/-!
# Arrival-time identity for the residual path

Source: `ch-poisson.tex:554–561`, where the waits after observing `N_s=m` are
`E_{m+1}-(s-T_m), E_{m+2}, ...`. This module proves the pathwise identity for
their partial sums: after `n+1` residual waits, the arrival time is exactly
`T_{m+n+1}-s`.

This is a deterministic link between the source's residual-wait formula and
the counting path. Conditional independence and the process-level PPS claim
remain separate obligations.
-/

namespace ProSto.Poisson

/-- The residual interarrival sequence after observing at `s` with exactly
`m` arrivals. The first wait is shifted by the elapsed time; later waits are
unchanged, as in the source proof. -/
def ppsResidualWaits (E : ℕ → ℝ) (m : ℕ) (s : ℝ) : ℕ → ℝ := fun k =>
  if k = 1 then E (m + 1) - (s - ppsArrivalTime E m) else E (m + k)

/-- The partial sums of the residual sequence equal the original arrival
times shifted by `s`. The index `n+1` corresponds to the first `n+1` residual
waits, so the zero-wait case does not require an artificial equality `T_m=s`.
-/
theorem ppsArrivalTime_residualWaits_succ
    (E : ℕ → ℝ) (m n : ℕ) (s : ℝ) :
    ppsArrivalTime (ppsResidualWaits E m s) (n + 1) =
      ppsArrivalTime E (m + n + 1) - s := by
  induction n with
  | zero =>
      have hzero : ppsArrivalTime (ppsResidualWaits E m s) 0 = 0 := by
        simp [ppsArrivalTime]
      rw [ppsArrivalTime_succ, hzero]
      simp [ppsResidualWaits]
      rw [ppsArrivalTime_succ]
      ring
  | succ n ih =>
      rw [ppsArrivalTime_succ, ih]
      simp [ppsResidualWaits]
      have htimes : ppsArrivalTime E (m + n + 2) =
          ppsArrivalTime E (m + n) + E (m + n + 1) + E (m + n + 2) := by
        rw [show m + n + 2 = (m + n + 1) + 1 by omega,
          ppsArrivalTime_succ,
          show m + n + 1 = (m + n) + 1 by omega,
          ppsArrivalTime_succ]
      rw [show m + (n + 1 + 1) = m + n + 2 by omega,
        show m + (n + 1) + 1 = m + n + 2 by omega,
        htimes]
      rw [show m + n + 1 = (m + n) + 1 by omega, ppsArrivalTime_succ]
      ring

end ProSto.Poisson
