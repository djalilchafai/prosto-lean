import ProSto.Markov.PeriodReturnFiniteGcd
import ProSto.Markov.PeriodReturnSemigroup

/-!
# Splitting the finite Bézout combination into return times

Source: `ch-markov.tex`, proof of `periode` (iii), lines 2518–2534. The
preceding module supplies a finite Bézout combination of the enumerated return
times. Here we split its integer coefficients into positive and negative
parts, show the corresponding sums are return times when nonzero, and add one
fixed return time to both sums to ensure the negative part is positive, as in
the text. The final theorem feeds this pair into the Euclidean-division lemma.
-/

namespace ProSto.Markov

/-- The positive part of an integer coefficient, viewed as a natural number. -/
def returnCoeffPositive (z : ℤ) : ℕ := if 0 < z then z.toNat else 0

/-- The absolute value of the negative part of an integer coefficient. -/
def returnCoeffNegative (z : ℤ) : ℕ := if z < 0 then (-z).toNat else 0

theorem returnCoeff_split (z : ℤ) :
    (returnCoeffPositive z : ℤ) - (returnCoeffNegative z : ℤ) = z := by
  by_cases hp : 0 < z
  · have hn : ¬ z < 0 := by omega
    simp [returnCoeffPositive, returnCoeffNegative, hp, hn,
      Int.toNat_of_nonneg (le_of_lt hp)]
  · by_cases hn : z < 0
    · have hpos : ¬ 0 < z := hp
      have hneg : 0 ≤ -z := by omega
      simp [returnCoeffPositive, returnCoeffNegative, hpos, hn,
        Int.toNat_of_nonneg hneg]
    · have hz : z = 0 := by omega
      simp [returnCoeffPositive, returnCoeffNegative, hz]

private theorem positive_multiple_mem_of_additive
    (S : Set ℕ) (hadd : ∀ ⦃m n⦄, m ∈ S → n ∈ S → m + n ∈ S)
    (x : ℕ) (hx : x ∈ S) : ∀ k, 0 < k → k * x ∈ S := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · simpa [hk0] using hx
      · have hkpos : 0 < k := by omega
        have hks : k * x ∈ S := ih hkpos
        have hsum : k * x + x ∈ S := hadd hks hx
        simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hsum

private theorem multiple_zero_or_mem
    (S : Set ℕ) (hadd : ∀ ⦃m n⦄, m ∈ S → n ∈ S → m + n ∈ S)
    (x k : ℕ) (hx : x ∈ S) : k * x = 0 ∨ k * x ∈ S := by
  by_cases hk : k = 0
  · left
    simp [hk]
  · right
    exact positive_multiple_mem_of_additive S hadd x hx k (Nat.pos_of_ne_zero hk)

private theorem finite_scaled_sum_zero_or_mem
    (S : Set ℕ) (hadd : ∀ ⦃m n⦄, m ∈ S → n ∈ S → m + n ∈ S)
    (F : Finset ℕ) (times coeff : ℕ → ℕ)
    (htimes : ∀ i ∈ F, times i ∈ S) :
    (∑ i ∈ F, coeff i * times i) = 0 ∨ (∑ i ∈ F, coeff i * times i) ∈ S := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      left
      simp
  | @insert a F ha ih =>
      have hterm := multiple_zero_or_mem S hadd (times a) (coeff a)
        (htimes a (Finset.mem_insert_self a F))
      have hrest := ih (fun i hi => htimes i (Finset.mem_insert_of_mem hi))
      rw [Finset.sum_insert ha]
      rcases hterm with hterm | hterm <;> rcases hrest with hrest | hrest
      · left
        simp [hterm, hrest]
      · right
        simpa [hterm] using hrest
      · right
        simpa [hrest, Nat.add_comm] using hterm
      · right
        exact hadd hterm hrest

private theorem positive_sum_dvd
    (d : ℕ) (F : Finset ℕ) (times coeff : ℕ → ℕ)
    (hdvd : ∀ i ∈ F, d ∣ times i) :
    d ∣ ∑ i ∈ F, coeff i * times i := by
  apply Finset.dvd_sum
  intro i hi
  exact dvd_mul_of_dvd_right (hdvd i hi) (coeff i)

/-- Bézout's finite combination gives two positive return times `a,b` with
`b = d + a` and `d ∣ a`. The enumeration is positive, takes values in `S`,
and is onto `S`; `d` is its PGCD from `returnPeriodGcd`. -/
theorem return_times_bezout_pair
    (S : Set ℕ) (times : ℕ → ℕ)
    (hadd : ∀ ⦃m n⦄, m ∈ S → n ∈ S → m + n ∈ S)
    (htimesPos : ∀ i, 0 < times i)
    (htimesMem : ∀ i, times i ∈ S)
    (henum : ∀ x, x ∈ S → ∃ i, times i = x) :
    ∃ a b : ℕ,
      0 < a ∧ a ∈ S ∧ b ∈ S ∧
        b = returnPeriodGcd times + a ∧ returnPeriodGcd times ∣ a := by
  let d := returnPeriodGcd times
  obtain ⟨N, coeff, hbezout⟩ := returnPeriodGcd_bezout_combination times htimesPos
  let F := Finset.range (N + 1)
  let positiveSum : ℕ := ∑ i ∈ F, returnCoeffPositive (coeff i) * times i
  let negativeSum : ℕ := ∑ i ∈ F, returnCoeffNegative (coeff i) * times i
  have hsplitSum :
      (∑ i ∈ F, (times i : ℤ) * coeff i) =
        (positiveSum : ℤ) - (negativeSum : ℤ) := by
    dsimp [positiveSum, negativeSum]
    simp only [Nat.cast_sum, Nat.cast_mul]
    calc
      (∑ i ∈ F, (times i : ℤ) * coeff i) =
          ∑ i ∈ F, (times i : ℤ) *
            ((returnCoeffPositive (coeff i) : ℤ) - (returnCoeffNegative (coeff i) : ℤ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [returnCoeff_split]
      _ = (∑ i ∈ F, (times i : ℤ) * (returnCoeffPositive (coeff i) : ℤ)) -
          (∑ i ∈ F, (times i : ℤ) * (returnCoeffNegative (coeff i) : ℤ)) := by
        calc
          (∑ i ∈ F, (times i : ℤ) *
              ((returnCoeffPositive (coeff i) : ℤ) - (returnCoeffNegative (coeff i) : ℤ))) =
              ∑ i ∈ F, ((times i : ℤ) * (returnCoeffPositive (coeff i) : ℤ) -
                (times i : ℤ) * (returnCoeffNegative (coeff i) : ℤ)) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
          _ = (∑ i ∈ F, (times i : ℤ) * (returnCoeffPositive (coeff i) : ℤ)) -
              (∑ i ∈ F, (times i : ℤ) * (returnCoeffNegative (coeff i) : ℤ)) := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ i ∈ F, (returnCoeffPositive (coeff i) : ℤ) * times i) -
          (∑ i ∈ F, (returnCoeffNegative (coeff i) : ℤ) * times i) := by
        congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  have hdecomp : (d : ℤ) = (positiveSum : ℤ) - (negativeSum : ℤ) := by
    dsimp [d, F, positiveSum, negativeSum]
    rw [hbezout]
    exact hsplitSum
  have hnatural : positiveSum = d + negativeSum := by
    have hcast : (positiveSum : ℤ) = (d + negativeSum : ℕ) := by
      rw [Nat.cast_add]
      linarith [hdecomp]
    exact_mod_cast hcast
  have htimesInF : ∀ i ∈ F, times i ∈ S := by
    intro i hi
    exact htimesMem i
  have hpositiveZeroOrMem := finite_scaled_sum_zero_or_mem S hadd F times
    (fun i => returnCoeffPositive (coeff i)) htimesInF
  have hnegativeZeroOrMem := finite_scaled_sum_zero_or_mem S hadd F times
    (fun i => returnCoeffNegative (coeff i)) htimesInF
  have hpositiveZeroOrMem' : positiveSum = 0 ∨ positiveSum ∈ S := by
    simpa [positiveSum] using hpositiveZeroOrMem
  have hnegativeZeroOrMem' : negativeSum = 0 ∨ negativeSum ∈ S := by
    simpa [negativeSum] using hnegativeZeroOrMem
  have hs : times 0 ∈ S := htimesMem 0
  let a := negativeSum + times 0
  let b := positiveSum + times 0
  have haMem : a ∈ S := by
    dsimp [a]
    rcases hnegativeZeroOrMem' with hz | hmem
    · rw [hz]
      simpa using hs
    · exact hadd hmem hs
  have hbMem : b ∈ S := by
    dsimp [b]
    rcases hpositiveZeroOrMem' with hz | hmem
    · rw [hz]
      simpa using hs
    · exact hadd hmem hs
  have hdpos : 0 < d := by
    dsimp [d]
    obtain ⟨M, hstable⟩ := exists_returnPrefixGcd_stable times htimesPos
    rw [← hstable M le_rfl]
    exact returnPrefixGcd_pos times htimesPos M
  have haPos : 0 < a := by
    dsimp [a]
    have ht0pos := htimesPos 0
    omega
  have hdvdAllS : ∀ x, x ∈ S → d ∣ x := by
    intro x hx
    obtain ⟨i, hi⟩ := henum x hx
    rw [← hi]
    dsimp [d]
    exact returnPeriodGcd_dvd_term times htimesPos i
  have hdvdNegative : d ∣ negativeSum := by
    dsimp [negativeSum, F]
    apply positive_sum_dvd d (Finset.range (N + 1)) times
      (fun i => returnCoeffNegative (coeff i))
    intro i hi
    exact hdvdAllS (times i) (htimesMem i)
  have hdvdZeroTerm : d ∣ times 0 := hdvdAllS (times 0) hs
  have hdvdA : d ∣ a := by
    dsimp [a]
    exact Nat.dvd_add hdvdNegative hdvdZeroTerm
  have hbRelation : b = d + a := by
    dsimp [a, b]
    omega
  exact ⟨a, b, haPos, haMem, hbMem, hbRelation, hdvdA⟩

/-- Applying the source's Euclidean-division step to an already constructed
Bézout pair shows that all sufficiently large multiples belong to `S`. -/
theorem large_period_multiple_mem_of_bezout_pair
    (S : Set ℕ) (times : ℕ → ℕ)
    (hadd : ∀ ⦃m n⦄, m ∈ S → n ∈ S → m + n ∈ S)
    (htimesPos : ∀ i, 0 < times i)
    (a b : ℕ) (ha : 0 < a) (haS : a ∈ S) (hbS : b ∈ S)
    (hba : b = returnPeriodGcd times + a)
    (hda : returnPeriodGcd times ∣ a)
    {n : ℕ} (hn : a * (a + returnPeriodGcd times) ≤ n)
    (hdn : returnPeriodGcd times ∣ n) : n ∈ S := by
  have hdpos : 0 < returnPeriodGcd times := by
    obtain ⟨N, hstable⟩ := exists_returnPrefixGcd_stable times htimesPos
    rw [← hstable N le_rfl]
    exact returnPrefixGcd_pos times htimesPos N
  exact large_multiple_mem_additive_returnTimes S hadd
    (returnPeriodGcd times) a b hdpos ha haS hbS hba hda hn hdn

/-- The finite Bézout construction and the Euclidean-division lemma assemble
to the eventual-multiple conclusion for the enumerated additive set. -/
theorem exists_eventual_period_returns
    (S : Set ℕ) (times : ℕ → ℕ)
    (hadd : ∀ ⦃m n⦄, m ∈ S → n ∈ S → m + n ∈ S)
    (htimesPos : ∀ i, 0 < times i)
    (htimesMem : ∀ i, times i ∈ S)
    (henum : ∀ x, x ∈ S → ∃ i, times i = x) :
    ∃ a b : ℕ,
      0 < a ∧ a ∈ S ∧ b ∈ S ∧
        b = returnPeriodGcd times + a ∧ returnPeriodGcd times ∣ a ∧
        ∀ n, a * (a + returnPeriodGcd times) ≤ n →
          returnPeriodGcd times ∣ n → n ∈ S := by
  obtain ⟨a, b, ha, haS, hbS, hba, hda⟩ :=
    return_times_bezout_pair S times hadd htimesPos htimesMem henum
  refine ⟨a, b, ha, haS, hbS, hba, hda, ?_⟩
  intro n hn hdn
  exact large_period_multiple_mem_of_bezout_pair S times hadd htimesPos
    a b ha haS hbS hba hda hn hdn

end ProSto.Markov
