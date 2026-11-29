import ProSto.Markov.PeriodReturnKernelClosure

/-!
# Closure of real-kernel positive return times under addition

Source: `ch-markov.tex`, proof of `periode` (iii), lines 2528–2531. The real
iterates are bridged to the countable ENNReal iterates using the explicit
nonnegativity, stochastic-row, and convolution-summability estimates from
`KernelIteratesAndPaths.lean`. The ENNReal Chapman–Kolmogorov return-time
closure is then transferred back to the real-valued iterates.
-/

namespace ProSto.Markov

variable {α : Type*} [Countable α] [DecidableEq α]

/-- Positive integer return times for a real-valued transition kernel. -/
def PositiveRealReturnTime (K : α → α → ℝ) (x : α) : Set ℕ :=
  {n | 0 < n ∧ 0 < realKernelPower K n x x}

/-- Under nonnegative entries and stochastic rows, positive return times of
the real iterates are closed under addition. The proof follows the source's
real iterates and transfers positivity through their ENNReal representation. -/
theorem positiveRealReturnTime_add_closed
    (K : α → α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y)
    (hKrow : ∀ x, ∑' y, K x y = 1)
    (x : α) {m n : ℕ}
    (hm : m ∈ PositiveRealReturnTime K x)
    (hn : n ∈ PositiveRealReturnTime K x) :
    m + n ∈ PositiveRealReturnTime K x := by
  rcases hm with ⟨hmpos, hmreturn⟩
  rcases hn with ⟨hnpos, hnreturn⟩
  have hbounds := realKernelPower_bounds_and_convolution_summable K hK hKrow
  have hmENN : m ∈ PositiveReturnTime (realKernelENN K) x := by
    refine ⟨hmpos, ?_⟩
    exact (realKernelPower_pos_iff_countableKernelPower_pos K hK hbounds.2
      m x x).mp hmreturn
  have hnENN : n ∈ PositiveReturnTime (realKernelENN K) x := by
    refine ⟨hnpos, ?_⟩
    exact (realKernelPower_pos_iff_countableKernelPower_pos K hK hbounds.2
      n x x).mp hnreturn
  have hsumENN := positiveReturnTime_add_closed (realKernelENN K) x hmENN hnENN
  rcases hsumENN with ⟨hsumpos, hsumreturn⟩
  refine ⟨hsumpos, ?_⟩
  exact (realKernelPower_pos_iff_countableKernelPower_pos K hK hbounds.2
    (m + n) x x).mpr hsumreturn

end ProSto.Markov
