import Mathlib.Data.Nat.Log
import Mathlib.Basic.NNReal.Basic

/-!
# Covering large times by dyadic blocks

The source uses that every sufficiently large time lies in an interval
`[2^n, 2^(n+1)]`. This file isolates the elementary covering fact.
-/

namespace ProSto.Brownian

open scoped NNReal

/-- Every nonnegative real time at least one lies in a dyadic block. -/
theorem exists_dyadic_interval_cover (t : ℝ≥0) (ht : 1 ≤ t) :
    ∃ n : ℕ, (2 : ℝ≥0) ^ n ≤ t ∧ t ≤ (2 : ℝ≥0) ^ (n + 1) := by
  let m : ℕ := ⌊(t : ℝ)⌋₊
  have hm_le : (m : ℝ) ≤ t := Nat.floor_le (by positivity)
  have ht_real : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hm_ne : m ≠ 0 := by
    intro hm
    have ht_lt : (t : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hm] at ht_lt
    norm_num at ht_lt
    exact (not_lt_of_ge ht_real ht_lt)
  let n : ℕ := Nat.log 2 m
  have hpow_le : 2 ^ n ≤ m := by
    simpa [n] using Nat.pow_log_le_self 2 hm_ne
  have hm_lt_pow : m < 2 ^ (n + 1) := by
    simpa [n, Nat.succ_eq_add_one] using
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hm_succ_le_pow : m + 1 ≤ 2 ^ (n + 1) := by omega
  have ht_lt_pow : (t : ℝ) < (2 : ℝ) ^ (n + 1) := by
    have hfloor_lt : (t : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hcast_le : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hm_succ_le_pow
    exact hfloor_lt.trans_le hcast_le
  refine ⟨n, ?_, ?_⟩
  · have hpow_le_real : (2 : ℝ) ^ n ≤ (m : ℝ) := by exact_mod_cast hpow_le
    exact_mod_cast hpow_le_real.trans hm_le
  · exact_mod_cast ht_lt_pow.le

end ProSto.Brownian
