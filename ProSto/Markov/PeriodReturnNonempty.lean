import ProSto.Markov.PeriodReturnRealKernelClosure
import ProSto.Markov.PeriodReturnEnumeration
import ProSto.Markov.PeriodReturnFiniteGcd

/-!
# Non-vacuity of positive return times under irreducibility

Source: `ch-markov.tex`, definition of irreducibility at lines 935–937 and
proof of `periode` (iii), lines 2445–2448. The course defines irreducibility
by requiring, for every pair of states, a positive iterate at some strictly
positive time. Taking the pair `(x,x)` gives a positive return time directly.
This supplies the nonempty-set hypothesis needed by the separately proved
enumeration and PGCD–Bézout steps.

The real-valued iterates here are the ones in
`KernelIteratesAndPaths.lean`. No stochasticity, recurrence, or auxiliary
path-existence premise is used for this implication.
-/

namespace ProSto.Markov

variable {α : Type*} [Countable α] [DecidableEq α]

/-- The source's irreducibility criterion, expressed using the real kernel
iterates defined in `KernelIteratesAndPaths.lean`. -/
def RealKernelIrreducible (K : α → α → ℝ) : Prop :=
  ∀ x y, ∃ n : ℕ, 1 ≤ n ∧ 0 < realKernelPower K n x y

omit [Countable α] in
/-- For an irreducible kernel, the source's set
`Dₓ = {n ≥ 1 : Pⁿ(x,x) > 0}` is nonempty: apply irreducibility to `(x,x)`. -/
theorem positiveRealReturnTime_nonempty_of_irreducible
    (K : α → α → ℝ) (hirr : RealKernelIrreducible K) (x : α) :
    (PositiveRealReturnTime K x).Nonempty := by
  obtain ⟨n, hn, hreturn⟩ := hirr x x
  exact ⟨n, hn, hreturn⟩

/-- The positive return times of an irreducible kernel can be enumerated by
the generic source-step construction. Each enumerated time is a return time,
the enumeration is surjective, and every term is positive. -/
theorem exists_positive_return_time_enumeration
    (K : α → α → ℝ) (hirr : RealKernelIrreducible K) (x : α) :
    ∃ times : ℕ → ℕ,
      (∀ i, times i ∈ PositiveRealReturnTime K x) ∧
      (∀ n, n ∈ PositiveRealReturnTime K x → ∃ i, times i = n) ∧
      (∀ i, 0 < times i) := by
  exact exists_positive_surjective_enumeration
    (PositiveRealReturnTime K x)
    (positiveRealReturnTime_nonempty_of_irreducible K hirr x)
    (by intro n hn; exact hn.1)

/-- The enumeration can be supplied directly to the finite-prefix PGCD
argument from `PeriodReturnFiniteGcd.lean`. This theorem exposes the exact
positive-sequence hypothesis required by its stabilization and Bézout lemmas. -/
theorem exists_period_gcd_bezout_data_of_irreducible
    (K : α → α → ℝ) (hirr : RealKernelIrreducible K) (x : α) :
    ∃ times : ℕ → ℕ, ∃ N : ℕ, ∃ c : ℕ → ℤ,
      (∀ i, times i ∈ PositiveRealReturnTime K x) ∧
      (∀ n, n ∈ PositiveRealReturnTime K x → ∃ i, times i = n) ∧
      ((returnPeriodGcd times : ℕ) : ℤ) =
        ∑ i ∈ Finset.range (N + 1), (times i : ℤ) * c i := by
  obtain ⟨times, hmem, hsurj, hpos⟩ :=
    exists_positive_return_time_enumeration K hirr x
  obtain ⟨N, c, hbezout⟩ := returnPeriodGcd_bezout_combination times hpos
  exact ⟨times, N, c, hmem, hsurj, hbezout⟩

end ProSto.Markov
