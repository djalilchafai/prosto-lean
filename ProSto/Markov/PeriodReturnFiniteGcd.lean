import Mathlib

/-!
# A finite return-time PGCD witness and its Bézout coefficients

Source: `ch-markov.tex`, proof of `periode` (iii), lines 2518–2534. The text
lists the positive return times, observes that the PGCDs of their finite
prefixes stabilize, and then invokes Bézout on a prefix with the limiting
PGCD. We model the enumeration by a positive sequence `times`; no Markov
kernel is needed for this arithmetic substep. -/

namespace ProSto.Markov

/-- The PGCD of the first `n + 1` terms of an enumeration of return times. -/
def returnPrefixGcd (times : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).gcd times

theorem returnPrefixGcd_succ (times : ℕ → ℕ) (n : ℕ) :
    returnPrefixGcd times (n + 1) = Nat.gcd (returnPrefixGcd times n) (times (n + 1)) := by
  simp only [returnPrefixGcd, Finset.range_add_one, Finset.gcd_insert]
  exact Nat.gcd_comm _ _

theorem returnPrefixGcd_dvd_step (times : ℕ → ℕ) (n : ℕ) :
    returnPrefixGcd times (n + 1) ∣ returnPrefixGcd times n := by
  rw [returnPrefixGcd_succ]
  exact Nat.gcd_dvd_left _ _

theorem returnPrefixGcd_dvd_of_le (times : ℕ → ℕ) :
    ∀ {i j : ℕ}, i ≤ j → returnPrefixGcd times j ∣ returnPrefixGcd times i := by
  intro i j hij
  induction j with
  | zero =>
      have hi : i = 0 := by omega
      subst i
      exact dvd_rfl
  | succ j ih =>
      by_cases h : i ≤ j
      · exact dvd_trans (returnPrefixGcd_dvd_step times j) (ih h)
      · have hi : i = j + 1 := by omega
        subst i
        exact dvd_rfl

theorem returnPrefixGcd_pos (times : ℕ → ℕ) (htimes : ∀ n, 0 < times n)
    (n : ℕ) : 0 < returnPrefixGcd times n := by
  have hdiv : returnPrefixGcd times n ∣ times 0 := by
    unfold returnPrefixGcd
    apply Finset.gcd_dvd
    simp
  by_contra h
  have hz : returnPrefixGcd times n = 0 := by omega
  have ht0 : times 0 = 0 := by simpa [hz] using hdiv
  exact (Nat.ne_of_gt (htimes 0)) ht0

/-- The least value among the prefix PGCDs. Because these PGCDs decrease by
 divisibility, this is the value at which the sequence stabilizes. -/
noncomputable def returnPeriodGcd (times : ℕ → ℕ) : ℕ :=
  sInf (Set.range (returnPrefixGcd times))

theorem exists_returnPrefixGcd_stable (times : ℕ → ℕ)
    (htimes : ∀ n, 0 < times n) :
    ∃ N, ∀ n, N ≤ n → returnPrefixGcd times n = returnPeriodGcd times := by
  have hrange : (Set.range (returnPrefixGcd times)).Nonempty :=
    ⟨returnPrefixGcd times 0, ⟨0, rfl⟩⟩
  have hmin : returnPeriodGcd times ∈ Set.range (returnPrefixGcd times) :=
    Nat.sInf_mem hrange
  rcases hmin with ⟨N, hN⟩
  refine ⟨N, fun n hNn => ?_⟩
  have hlow : returnPeriodGcd times ≤ returnPrefixGcd times n :=
    Nat.sInf_le ⟨n, rfl⟩
  have hdiv : returnPrefixGcd times n ∣ returnPrefixGcd times N :=
    returnPrefixGcd_dvd_of_le times hNn
  have hupp : returnPrefixGcd times n ≤ returnPrefixGcd times N :=
    Nat.le_of_dvd (returnPrefixGcd_pos times htimes N) hdiv
  rw [hN] at hupp
  omega

/-- The stabilized prefix PGCD divides every term of the enumeration. -/
theorem returnPeriodGcd_dvd_term (times : ℕ → ℕ)
    (htimes : ∀ n, 0 < times n) (i : ℕ) :
    returnPeriodGcd times ∣ times i := by
  obtain ⟨N, hstable⟩ := exists_returnPrefixGcd_stable times htimes
  let m := max N i
  have hNm : N ≤ m := le_max_left _ _
  have him : i ≤ m := le_max_right _ _
  have hstablem : returnPrefixGcd times m = returnPeriodGcd times := hstable m hNm
  have hdiv : returnPrefixGcd times m ∣ times i := by
    unfold returnPrefixGcd
    apply Finset.gcd_dvd
    have hiRange : i ∈ Finset.range (m + 1) := by
      simp only [Finset.mem_range]
      omega
    exact hiRange
  rw [hstablem] at hdiv
  exact hdiv

/-- Any common divisor of all terms divides the stabilized prefix PGCD, so it
 is the PGCD of the whole enumerated family. -/
theorem common_dvd_returnPeriodGcd (times : ℕ → ℕ)
    (htimes : ∀ n, 0 < times n) (c : ℕ)
    (hc : ∀ n, c ∣ times n) : c ∣ returnPeriodGcd times := by
  obtain ⟨N, hstable⟩ := exists_returnPrefixGcd_stable times htimes
  have hfinite : c ∣ returnPrefixGcd times N := by
    unfold returnPrefixGcd
    apply Finset.dvd_gcd
    intro i hi
    exact hc i
  rw [← hstable N le_rfl]
  exact hfinite

/-- The source's stabilization argument yields a finite prefix whose PGCD is
 the PGCD of all return times. -/
theorem finite_prefix_has_returnPeriodGcd (times : ℕ → ℕ)
    (htimes : ∀ n, 0 < times n) :
    ∃ N, returnPrefixGcd times N = returnPeriodGcd times := by
  obtain ⟨N, hstable⟩ := exists_returnPrefixGcd_stable times htimes
  exact ⟨N, hstable N le_rfl⟩

/-- A finite PGCD is an integer linear combination of the members of that
finite family, by induction using the two-number Bézout identity. -/
theorem finset_gcd_int_linear_combination {ι : Type*} [DecidableEq ι]
    (F : Finset ι) (f : ι → ℕ) :
    ∃ c : ι → ℤ, ((F.gcd f : ℕ) : ℤ) = ∑ i ∈ F, (f i : ℤ) * c i := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      refine ⟨fun _ => 0, ?_⟩
      simp
  | @insert a F ha ih =>
      obtain ⟨c, hc⟩ := ih
      let g : ℕ := F.gcd f
      let A : ℤ := Int.gcdA (f a : ℤ) (g : ℤ)
      let B : ℤ := Int.gcdB (f a : ℤ) (g : ℤ)
      let c' : ι → ℤ := fun i => if i = a then A else B * c i
      refine ⟨c', ?_⟩
      rw [Finset.gcd_insert]
      change ((Nat.gcd (f a) (F.gcd f) : ℕ) : ℤ) = _
      rw [← Int.gcd_natCast_natCast]
      rw [Finset.sum_insert ha]
      simp only [c', ite_eq_left]
      have htail : (∑ i ∈ F, (f i : ℤ) * (if i = a then A else B * c i)) =
          (∑ i ∈ F, (f i : ℤ) * c i) * B := by
        calc
          (∑ i ∈ F, (f i : ℤ) * (if i = a then A else B * c i)) =
              ∑ i ∈ F, ((f i : ℤ) * c i) * B := by
            apply Finset.sum_congr rfl
            intro i hi
            have hne : i ≠ a := fun hia => ha (hia ▸ hi)
            simp [hne]
            ring
          _ = (∑ i ∈ F, (f i : ℤ) * c i) * B := by rw [Finset.sum_mul]
      rw [htail]
      rw [← hc]
      dsimp [A, B]
      exact Int.gcd_eq_gcd_ab (f a : ℤ) (g : ℤ)

/-- Combining prefix stabilization with Bézout gives exactly the finite
integer combination of return times used by the next source step. -/
theorem returnPeriodGcd_bezout_combination (times : ℕ → ℕ)
    (htimes : ∀ n, 0 < times n) :
    ∃ N : ℕ, ∃ c : ℕ → ℤ,
      ((returnPeriodGcd times : ℕ) : ℤ) =
        ∑ i ∈ Finset.range (N + 1), (times i : ℤ) * c i := by
  obtain ⟨N, hN⟩ := finite_prefix_has_returnPeriodGcd times htimes
  obtain ⟨c, hc⟩ := finset_gcd_int_linear_combination
    (Finset.range (N + 1)) times
  refine ⟨N, c, ?_⟩
  rw [← hN]
  exact hc

end ProSto.Markov
