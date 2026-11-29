import ProSto.Markov.PeriodReturnNonempty

/-!
# Positive transition times have one residue modulo the return PGCD

Source: `ch-markov.tex`, proof of `periode` (ii), lines 2464–2475. For a
fixed source `x` and destination `y`, irreducibility supplies a positive
transition time `nxy` and a positive path back from `y` to `x`. Inserting
either `nxy` or any other positive transition time between the same paths
produces return times at `x`; their PGCD divisibility gives the same residue
modulo the PGCD of returns at `x`.
-/

open scoped ENNReal

namespace ProSto.Markov

variable {α : Type*} [Countable α] [DecidableEq α]

/-- Positive times at which the real iterates have a positive transition
from `x` to `y`. -/
def PositiveRealTransitionTime (K : α → α → ℝ) (x y : α) : Set ℕ :=
  {n | 0 < n ∧ 0 < realKernelPower K n x y}

private theorem countableKernelPower_add_lower_bound
    (K : α → α → ℝ≥0∞) (m n : ℕ) (x y z : α) :
    countableKernelPower K m x y * countableKernelPower K n y z ≤
      countableKernelPower K (m + n) x z := by
  rw [countableKernelPower_add]
  exact ENNReal.le_tsum (f := fun w => countableKernelPower K m x w *
    countableKernelPower K n w z) y

/-- Positivity of two consecutive real iterates implies positivity of their
composition. The proof transfers to `ENNReal`, applies the source's
Chapman–Kolmogorov sum, and transfers positivity back. -/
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

omit [Countable α] in
/-- Irreducibility gives a least positive transition time from `x` to `y`.
This is the `n_{x,y}` chosen in the source proof. -/
theorem exists_least_positive_real_transition_time
    (K : α → α → ℝ) (hirr : RealKernelIrreducible K) (x y : α) :
    ∃ nxy, nxy ∈ PositiveRealTransitionTime K x y ∧
      ∀ n, n ∈ PositiveRealTransitionTime K x y → nxy ≤ n := by
  classical
  have hexists : ∃ n, n ∈ PositiveRealTransitionTime K x y := by
    obtain ⟨n, hn, hpositive⟩ := hirr x y
    exact ⟨n, hn, hpositive⟩
  refine ⟨Nat.find hexists, Nat.find_spec hexists, ?_⟩
  intro n hn
  exact Nat.find_min' hexists hn

/-- Membership and surjectivity identify the stabilized prefix PGCD with the
PGCD of the enumerated return set, in its universal divisibility form. -/
theorem returnPeriodGcd_characterizes_returnSet
    (S : Set ℕ) (times : ℕ → ℕ)
    (htimesPositive : ∀ i, 0 < times i)
    (htimesMember : ∀ i, times i ∈ S)
    (htimesSurjective : ∀ n, n ∈ S → ∃ i, times i = n) :
    ∀ c, (∀ n, n ∈ S → c ∣ n) ↔ c ∣ returnPeriodGcd times := by
  intro c
  constructor
  · intro hc
    apply common_dvd_returnPeriodGcd times htimesPositive c
    intro i
    exact hc (times i) (htimesMember i)
  · intro hc n hn
    obtain ⟨i, hi⟩ := htimesSurjective n hn
    rw [← hi]
    exact Nat.dvd_trans hc (returnPeriodGcd_dvd_term times htimesPositive i)

/-- Every positive transition time from `x` to `y` is congruent to a chosen
positive transition time, modulo the stabilized PGCD of a positive surjective
enumeration of returns at `x`. This is the divisibility argument in the
source proof of `periode` (ii). -/
theorem positiveTransitionTimes_modEq_of_returnPGCD
    (K : α → α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y)
    (hKrow : ∀ x, ∑' y, K x y = 1)
    (hirr : RealKernelIrreducible K)
    (x y : α)
    (returnTimes : ℕ → ℕ)
    (hReturnPositive : ∀ i, 0 < returnTimes i)
    (hReturnMember : ∀ i, returnTimes i ∈ PositiveRealReturnTime K x)
    (hReturnSurjective : ∀ n, n ∈ PositiveRealReturnTime K x →
      ∃ i, returnTimes i = n)
    {nxy n : ℕ}
    (hnxy : nxy ∈ PositiveRealTransitionTime K x y)
    (hn : n ∈ PositiveRealTransitionTime K x y) :
    Nat.ModEq (returnPeriodGcd returnTimes) n nxy := by
  have hbounds := realKernelPower_bounds_and_convolution_summable K hK hKrow
  have hSummable := hbounds.2
  obtain ⟨m, hm, hback⟩ := hirr y x
  have hcycle₀Real := realKernelPower_compose_positive K hK hSummable
    hnxy.2 hback
  have hcycleReal := realKernelPower_compose_positive K hK hSummable
    hn.2 hback
  have hcycle₀ : nxy + m ∈ PositiveRealReturnTime K x := by
    exact ⟨by omega, hcycle₀Real⟩
  have hcycle : n + m ∈ PositiveRealReturnTime K x := by
    exact ⟨by omega, hcycleReal⟩
  have hdAllReturns : ∀ k, k ∈ PositiveRealReturnTime K x →
      returnPeriodGcd returnTimes ∣ k := by
    have hspec := returnPeriodGcd_characterizes_returnSet
      (PositiveRealReturnTime K x) returnTimes hReturnPositive
      hReturnMember hReturnSurjective (returnPeriodGcd returnTimes)
    exact hspec.mpr dvd_rfl
  have hdcycle₀ := hdAllReturns (nxy + m) hcycle₀
  have hdcycle := hdAllReturns (n + m) hcycle
  have hmod₀ : Nat.ModEq (returnPeriodGcd returnTimes) (nxy + m) 0 :=
    hdcycle₀.modEq_zero_nat
  have hmod : Nat.ModEq (returnPeriodGcd returnTimes) (n + m) 0 :=
    hdcycle.modEq_zero_nat
  have hsame : Nat.ModEq (returnPeriodGcd returnTimes) (n + m) (nxy + m) :=
    hmod.trans hmod₀.symm
  exact hsame.add_right_cancel' m

/-- In particular, the source's least time `n_{x,y}` has the common residue
of every positive transition time from `x` to `y`. -/
theorem exists_least_transition_time_residue
    (K : α → α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y)
    (hKrow : ∀ x, ∑' y, K x y = 1)
    (hirr : RealKernelIrreducible K)
    (x y : α)
    (returnTimes : ℕ → ℕ)
    (hReturnPositive : ∀ i, 0 < returnTimes i)
    (hReturnMember : ∀ i, returnTimes i ∈ PositiveRealReturnTime K x)
    (hReturnSurjective : ∀ n, n ∈ PositiveRealReturnTime K x →
      ∃ i, returnTimes i = n) :
    ∃ nxy, nxy ∈ PositiveRealTransitionTime K x y ∧
      (∀ n, n ∈ PositiveRealTransitionTime K x y → nxy ≤ n) ∧
      (∀ n, n ∈ PositiveRealTransitionTime K x y →
        Nat.ModEq (returnPeriodGcd returnTimes) n nxy) := by
  obtain ⟨nxy, hnxy, hleast⟩ := exists_least_positive_real_transition_time
    K hirr x y
  refine ⟨nxy, hnxy, hleast, ?_⟩
  intro n hn
  exact positiveTransitionTimes_modEq_of_returnPGCD K hK hKrow hirr x y
    returnTimes hReturnPositive hReturnMember hReturnSurjective hnxy hn

end ProSto.Markov
