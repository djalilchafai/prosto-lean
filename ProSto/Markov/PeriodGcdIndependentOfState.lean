import ProSto.Markov.PeriodReturnNonempty

/-!
# The return-time PGCD is constant across states

Source: `ch-markov.tex`, proof of `periode` (i), lines 2445–2461. The source
concatenates a path from `x` to `y` with a path back, then inserts each return
at `y` between those same paths. This proves that the PGCD at `x` divides
every return time at `y`; reversing the states gives equality. We represent
the PGCDs by the stabilized prefix PGCDs of positive surjective enumerations.
-/

namespace ProSto.Markov

open scoped ENNReal

variable {α : Type*} [Countable α] [DecidableEq α]

private theorem countableKernelPower_add_lower_bound
    (K : α → α → ℝ≥0∞) (m n : ℕ) (x y z : α) :
    countableKernelPower K m x y * countableKernelPower K n y z ≤
      countableKernelPower K (m + n) x z := by
  rw [countableKernelPower_add]
  exact ENNReal.le_tsum (f := fun w => countableKernelPower K m x w *
    countableKernelPower K n w z) y

private theorem realKernelPower_compose_positive
    (K : α → α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y)
    (hSummable : ∀ n x y, Summable (fun z => realKernelPower K n x z * K z y))
    {m n : ℕ} {x y z : α}
    (hm : 0 < realKernelPower K m x y)
    (hn : 0 < realKernelPower K n y z) :
    0 < realKernelPower K (m + n) x z := by
  have hmENN := (realKernelPower_pos_iff_countableKernelPower_pos K hK
    hSummable m x y).mp hm
  have hnENN := (realKernelPower_pos_iff_countableKernelPower_pos K hK
    hSummable n y z).mp hn
  have hprod : 0 < countableKernelPower (realKernelENN K) m x y *
      countableKernelPower (realKernelENN K) n y z :=
    ENNReal.mul_pos (ne_of_gt hmENN) (ne_of_gt hnENN)
  have hsum := countableKernelPower_add_lower_bound
    (realKernelENN K) m n x y z
  exact (realKernelPower_pos_iff_countableKernelPower_pos K hK hSummable
    (m + n) x z).mpr (lt_of_lt_of_le hprod hsum)

/-- The stabilized PGCD for an enumeration of returns at `x` divides the
stabilized PGCD for an enumeration at `y`. The proof follows the course's
fixed-path argument and assumes only the explicit hypotheses needed to read
positive real iterates through their countable Chapman–Kolmogorov sums. -/
theorem returnPeriodGcd_divides_of_irreducible
    (K : α → α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y)
    (hKrow : ∀ x, ∑' y, K x y = 1)
    (hirr : RealKernelIrreducible K)
    (x y : α)
    (timesX timesY : ℕ → ℕ)
    (hXpos : ∀ i, 0 < timesX i)
    (hXonto : ∀ n, n ∈ PositiveRealReturnTime K x → ∃ i, timesX i = n)
    (hYpos : ∀ i, 0 < timesY i)
    (hYmem : ∀ i, timesY i ∈ PositiveRealReturnTime K y) :
    returnPeriodGcd timesX ∣ returnPeriodGcd timesY := by
  have hbounds := realKernelPower_bounds_and_convolution_summable K hK hKrow
  have hSummable := hbounds.2
  obtain ⟨a, ha, hxy⟩ := hirr x y
  obtain ⟨b, hb, hyx⟩ := hirr y x
  have hcycleReal := realKernelPower_compose_positive K hK hSummable hxy hyx
  have hcycle : a + b ∈ PositiveRealReturnTime K x := by
    refine ⟨by omega, hcycleReal⟩
  have hdcycle : returnPeriodGcd timesX ∣ a + b := by
    obtain ⟨i, hi⟩ := hXonto (a + b) hcycle
    rw [← hi]
    exact returnPeriodGcd_dvd_term timesX hXpos i
  have hdall : ∀ k, k ∈ PositiveRealReturnTime K y →
      returnPeriodGcd timesX ∣ k := by
    intro k hk
    have hxyLoop : 0 < realKernelPower K (a + k) x y :=
      realKernelPower_compose_positive K hK hSummable hxy hk.2
    have hfullReal' : 0 < realKernelPower K ((a + k) + b) x x :=
      realKernelPower_compose_positive K hK hSummable hxyLoop hyx
    have hfullReal : 0 < realKernelPower K (a + (k + b)) x x := by
      simpa only [Nat.add_assoc] using hfullReal'
    have hfull : a + (k + b) ∈ PositiveRealReturnTime K x := by
      refine ⟨by omega, hfullReal⟩
    have hdFull : returnPeriodGcd timesX ∣ a + (k + b) := by
      obtain ⟨i, hi⟩ := hXonto (a + (k + b)) hfull
      rw [← hi]
      exact returnPeriodGcd_dvd_term timesX hXpos i
    have hlen : a + (k + b) = (a + b) + k := by
      calc
        a + (k + b) = a + (b + k) := congrArg (a + ·) (Nat.add_comm k b)
        _ = (a + b) + k := (Nat.add_assoc a b k).symm
    rw [hlen] at hdFull
    have hsub : ((a + b) + k) - (a + b) = k := by omega
    rw [← hsub]
    exact Nat.dvd_sub hdFull hdcycle
  apply common_dvd_returnPeriodGcd timesY hYpos
  intro i
  exact hdall (timesY i) (hYmem i)

/-- For any positive surjective enumerations of the return sets, the course's
period PGCD does not depend on the state. -/
theorem returnPeriodGcd_eq_of_irreducible
    (K : α → α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y)
    (hKrow : ∀ x, ∑' y, K x y = 1)
    (hirr : RealKernelIrreducible K)
    (x y : α)
    (timesX timesY : ℕ → ℕ)
    (hXpos : ∀ i, 0 < timesX i)
    (hXmem : ∀ i, timesX i ∈ PositiveRealReturnTime K x)
    (hXonto : ∀ n, n ∈ PositiveRealReturnTime K x → ∃ i, timesX i = n)
    (hYpos : ∀ i, 0 < timesY i)
    (hYmem : ∀ i, timesY i ∈ PositiveRealReturnTime K y)
    (hYonto : ∀ n, n ∈ PositiveRealReturnTime K y → ∃ i, timesY i = n) :
    returnPeriodGcd timesX = returnPeriodGcd timesY := by
  apply Nat.dvd_antisymm
  · exact returnPeriodGcd_divides_of_irreducible K hK hKrow hirr x y
      timesX timesY hXpos hXonto hYpos hYmem
  · exact returnPeriodGcd_divides_of_irreducible K hK hKrow hirr y x
      timesY timesX hYpos hYonto hXpos hXmem

/-- Every irreducible kernel admits positive return-time enumerations whose
stabilized PGCDs agree at any two states. -/
theorem exists_equal_returnPeriodGcd_enumerations
    (K : α → α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y)
    (hKrow : ∀ x, ∑' y, K x y = 1)
    (hirr : RealKernelIrreducible K)
    (x y : α) :
    ∃ timesX timesY : ℕ → ℕ,
      (∀ i, 0 < timesX i) ∧
      (∀ i, timesX i ∈ PositiveRealReturnTime K x) ∧
      (∀ n, n ∈ PositiveRealReturnTime K x → ∃ i, timesX i = n) ∧
      (∀ i, 0 < timesY i) ∧
      (∀ i, timesY i ∈ PositiveRealReturnTime K y) ∧
      (∀ n, n ∈ PositiveRealReturnTime K y → ∃ i, timesY i = n) ∧
      returnPeriodGcd timesX = returnPeriodGcd timesY := by
  obtain ⟨timesX, hXmem, hXonto, hXpos⟩ :=
    exists_positive_return_time_enumeration K hirr x
  obtain ⟨timesY, hYmem, hYonto, hYpos⟩ :=
    exists_positive_return_time_enumeration K hirr y
  exact ⟨timesX, timesY, hXpos, hXmem, hXonto, hYpos, hYmem, hYonto,
    returnPeriodGcd_eq_of_irreducible K hK hKrow hirr x y
      timesX timesY hXpos hXmem hXonto hYpos hYmem hYonto⟩

end ProSto.Markov
