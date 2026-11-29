import Mathlib

/-!
# The numerical semigroup step in the proof of the period theorem

Source: `ch-markov.tex`, proof of `periode` (iii), lines 2510–2545.

The source first obtains a finite Bézout decomposition of the period as a
difference of two positive return times. This file isolates the subsequent
division argument: from an additive set of positive return times containing
`a` and `b = d + a`, with `d ∣ a`, every sufficiently large multiple of `d`
belongs to the set. The finite-GCD/Bézout construction of `a` and `b`, and the
probabilistic identification of return-time addition, are separate steps.
-/

namespace ProSto.Markov

/-- The source's Euclidean-division step: if `d = b - a`, with `a` and `b`
positive return times, then every multiple of `d` above the source threshold
`a * (a + d)` is a return time. -/
theorem large_multiple_mem_additive_returnTimes
    (S : Set ℕ) (hadd : ∀ ⦃m n⦄, m ∈ S → n ∈ S → m + n ∈ S)
    (d a b : ℕ) (hd : 0 < d) (ha : 0 < a)
    (haS : a ∈ S) (hbS : b ∈ S) (hba : b = d + a) (hda : d ∣ a)
    {n : ℕ} (hn : a * (a + d) ≤ n) (hdn : d ∣ n) : n ∈ S := by
  let q := n / a
  let r := n % a
  have hdiv : n = q * a + r := by
    dsimp [q, r]
    calc
      n = a * (n / a) + n % a := (Nat.div_add_mod n a).symm
      _ = n / a * a + n % a := by rw [Nat.mul_comm a (n / a)]
  have hrlt : r < a := Nat.mod_lt _ ha
  have hda_dvd_r : d ∣ r := by
    have hsum : d ∣ q * a + r := by simpa [hdiv] using hdn
    have hqa : d ∣ q * a := dvd_mul_of_dvd_right hda q
    exact (Nat.dvd_add_right hqa).mp hsum
  have hqLower : a ≤ q := by
    by_contra hnot
    have hq : q < a := Nat.lt_of_not_ge hnot
    have hr : r < a := hrlt
    have hsmall : n < a * (a + d) := by
      have hqplus : q + 1 ≤ a := by omega
      have hsmall' : q * a + r < (q + 1) * a := by nlinarith [hrlt, ha]
      have hmul : (q + 1) * a ≤ a * a := by nlinarith
      rw [hdiv]
      nlinarith [hd, ha, hsmall', hmul]
    exact (not_le_of_gt hsmall) hn
  let c := r / d
  have hrd : r = c * d := by
    dsimp [c]
    have hmod : r % d = 0 := Nat.mod_eq_zero_of_dvd hda_dvd_r
    exact (Nat.div_add_mod r d).symm.trans (by simp [hmod, Nat.mul_comm])
  have hrc : c < a := by
    by_contra hnot
    have hc : a ≤ c := Nat.le_of_not_gt hnot
    have hdc : d * a ≤ d * c := Nat.mul_le_mul_left d hc
    have har : a ≤ r := by
      calc
        a ≤ d * a := by nlinarith [hd, ha]
        _ ≤ d * c := hdc
        _ = r := by rw [hrd]; exact Nat.mul_comm d c
    omega
  have hqgec : c ≤ q := le_trans (Nat.le_of_lt hrc) hqLower
  have hdecomp : n = (q - c) * a + c * b := by
    calc
      n = q * a + c * d := by rw [hdiv, hrd]
      _ = (q - c) * a + c * (d + a) := by
        have hqc : q - c + c = q := Nat.sub_add_cancel hqgec
        calc
          q * a + c * d = (q - c + c) * a + c * d := by rw [hqc]
          _ = (q - c) * a + c * (d + a) := by ring
      _ = (q - c) * a + c * b := by rw [hba]
  have hmul_mem : ∀ k, 0 < k → k * a ∈ S := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases hk0 : k = 0
        · simpa [hk0] using haS
        · have hkpos : 0 < k := by omega
          have hkS := ih hkpos
          have : k * a + a ∈ S := hadd hkS haS
          simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
  have hmul_b_mem : ∀ k, 0 < k → k * b ∈ S := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases hk0 : k = 0
        · simpa [hk0] using hbS
        · have hkpos : 0 < k := by omega
          have hkS := ih hkpos
          have : k * b + b ∈ S := hadd hkS hbS
          simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
  rcases Nat.eq_zero_or_pos (q - c) with hfirst | hfirst
  · rw [hfirst, zero_mul, zero_add] at hdecomp
    rw [hdecomp]
    exact hmul_b_mem c (by omega)
  · by_cases hsecond : c = 0
    · simp [hsecond] at hdecomp
      rw [hdecomp]
      have hqpos : 0 < q := by simpa [hsecond] using hfirst
      exact hmul_mem q hqpos
    · have hsecondPos : 0 < c := Nat.pos_of_ne_zero hsecond
      rw [hdecomp]
      exact hadd (hmul_mem (q - c) hfirst) (hmul_b_mem c hsecondPos)

end ProSto.Markov
