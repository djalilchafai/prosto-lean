import ProSto.Markov.PeriodReturnNonempty
import ProSto.Markov.PeriodBezoutReturnTimes

/-!
# Eventually every multiple of the return-time PGCD is a return

Source: `ch-markov.tex`, proof of `periode` (iii), lines 2510–2538. This
module connects the previously proved real-kernel return-time closure, the
positive enumeration and finite PGCD–Bézout argument, and the Euclidean
division step. The threshold is the source threshold `a * (a + d)` where `a`
is made positive by adding one return time to the negative Bézout sum.
-/

namespace ProSto.Markov

variable {α : Type*} [Countable α] [DecidableEq α]

/-- Under the course's irreducibility criterion, nonnegative transition
weights and unit row masses, the positive return times at `x` contain all
sufficiently large multiples of their PGCD. The witness enumeration is
positive and surjective; the threshold is exactly the one produced by the
source's Bézout and Euclidean-division steps. -/
theorem exists_eventually_all_positive_return_multiples
    (K : α → α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y)
    (hKrow : ∀ x, ∑' y, K x y = 1)
    (hirr : RealKernelIrreducible K)
    (x : α) :
    ∃ times : ℕ → ℕ, ∃ a : ℕ,
      (∀ i, times i ∈ PositiveRealReturnTime K x) ∧
      (∀ n, n ∈ PositiveRealReturnTime K x → ∃ i, times i = n) ∧
      (∀ i, 0 < times i) ∧
      0 < a ∧
      a ∈ PositiveRealReturnTime K x ∧
      (returnPeriodGcd times + a) ∈ PositiveRealReturnTime K x ∧
      returnPeriodGcd times ∣ a ∧
      ∀ n, a * (a + returnPeriodGcd times) ≤ n →
        returnPeriodGcd times ∣ n → n ∈ PositiveRealReturnTime K x := by
  let S := PositiveRealReturnTime K x
  obtain ⟨times, hmem, honto, hpos⟩ :=
    exists_positive_return_time_enumeration K hirr x
  have hadd : ∀ ⦃m n⦄, m ∈ S → n ∈ S → m + n ∈ S := by
    intro m n hm hn
    exact positiveRealReturnTime_add_closed K hK hKrow x hm hn
  obtain ⟨a, b, ha, haS, hbS, hba, hda, hlarge⟩ :=
    exists_eventual_period_returns S times hadd hpos hmem honto
  refine ⟨times, a, hmem, honto, hpos, ha, ?_, ?_, hda, ?_⟩
  · simpa [S] using haS
  · have hbEq : b = returnPeriodGcd times + a := hba
    rw [← hbEq]
    simpa [S] using hbS
  · intro n hn hdn
    exact hlarge n hn hdn

end ProSto.Markov
