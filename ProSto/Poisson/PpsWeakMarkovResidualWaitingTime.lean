import ProSto.Poisson.ExponentialMeasureMemoryless

/-!
# Residual waiting time in the weak Markov proof

Source: `ch-poisson.tex`, proof of `pps-markov-faible`, lines 546–561. The
source conditions on `N_s=m` and fixed first `m` waiting times. Once their sum
`T_m` is fixed, the next waiting time is conditioned on
`E_{m+1} > s - T_m`; exponential memorylessness gives the law of the residual.

The repository has no counting-process/interarrival representation, so this
module formalizes the exact scalar conditional-law step with `T_m` as an
explicit parameter. It does not claim that the conditional law of
`E_{m+1}` given the process history is exponential; that requires the missing
independent-interarrival representation and its conditioning argument.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ProSto.Poisson

/-- Sum of the first `n` interarrival times, indexed so that `E 1` is the
first waiting time as in the course. -/
def ppsArrivalTime (E : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, E (k + 1)

/-- The event that exactly `m` arrivals have occurred by `s`, expressed using
the first `m+1` interarrival times. This is the algebraic decomposition used
at the start of the course's Markov proof. -/
theorem pps_count_m_event_waiting_time_decomposition
    (E : ℕ → ℝ) (m : ℕ) (s : ℝ) :
    (ppsArrivalTime E m ≤ s ∧ s < ppsArrivalTime E (m + 1)) ↔
      (ppsArrivalTime E m ≤ s ∧ E (m + 1) > s - ppsArrivalTime E m) := by
  rw [show ppsArrivalTime E (m + 1) = ppsArrivalTime E m + E (m + 1) by
    simp [ppsArrivalTime, Finset.sum_range_succ]]
  constructor
  · rintro ⟨hm, hnext⟩
    exact ⟨hm, by linarith⟩
  · rintro ⟨hm, hnext⟩
    exact ⟨hm, by linarith⟩

/-- The residual first waiting time after observing at `s`, when the sum of
the first `m` waiting times is `tₘ`. -/
def ppsResidualFirstWait (e s tₘ : ℝ) : ℝ := e - (s - tₘ)

/-- Later waiting times are unchanged by the observation at `s`, exactly as
in the source's formula `E'_n = E_{m+n}` for `n ≥ 2`. -/
def ppsResidualLaterWait (E : ℕ → ℝ) (m n : ℕ) : ℝ := E (m + n)

/-- For a fixed history with arrival time `tₘ`, conditioning the next
exponential waiting time on survival past `s-tₘ` and subtracting that elapsed
time gives the original exponential law. This is the conditional-law step
used in `pps-markov-faible`; independence from the fixed history remains a
separate process-level input. -/
theorem pps_conditional_residual_first_wait_law
    (rate : ℝ) (hrate : 0 < rate) (s tₘ : ℝ)
    (hElapsed : 0 ≤ s - tₘ) :
    (ProbabilityTheory.cond (ProbabilityTheory.expMeasure rate)
      (Ioi (s - tₘ))).map (fun e : ℝ => ppsResidualFirstWait e s tₘ) =
        ProbabilityTheory.expMeasure rate := by
  simpa [ppsResidualFirstWait] using
    ProSto.Poisson.ExponentialMeasureMemoryless.expMeasure_is_memoryless
      rate hrate (s - tₘ) hElapsed

end ProSto.Poisson
