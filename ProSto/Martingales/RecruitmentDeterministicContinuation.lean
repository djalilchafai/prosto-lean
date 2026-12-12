import Mathlib.Tactic

/-! The deterministic continuation values from the printed backward Snell
recursion. The argument n in this module is the source time n. -/
noncomputable section
namespace ProSto.Martingales

def recruitmentContinuation (N n : ℕ) : ℝ :=
  if n<N then
    (max ((n+1 : ℝ)/N) (recruitmentContinuation N (n+1)) +
      n * recruitmentContinuation N (n+1))/(n+1)
  else 0
termination_by N-n
decreasing_by omega

theorem recruitmentContinuation_eq_before (N n : ℕ) (hn : n<N) :
    recruitmentContinuation N n =
      (max ((n+1 : ℝ)/N) (recruitmentContinuation N (n+1)) +
        n * recruitmentContinuation N (n+1))/(n+1) := by
  rw [recruitmentContinuation.eq_1, ite_eq_left hn]

theorem recruitmentContinuation_eq_after (N n : ℕ) (hn : N≤n) :
    recruitmentContinuation N n=0 := by
  rw [recruitmentContinuation.eq_1, ite_eq_right (Nat.not_lt.mpr hn)]

theorem recruitmentContinuation_nonnegative (N n : ℕ) : 0≤recruitmentContinuation N n := by
  by_cases hn : n<N
  · rw [recruitmentContinuation_eq_before N n hn]
    have ih := recruitmentContinuation_nonnegative N (n+1)
    exact div_nonneg (add_nonneg (le_max_of_le_right ih) (mul_nonneg (Nat.cast_nonneg _) ih)) (by positivity)
  · rw [recruitmentContinuation_eq_after N n (Nat.le_of_not_gt hn)]
termination_by N-n
decreasing_by omega

theorem recruitmentContinuation_positive (N n : ℕ) (hn : n<N) : 0<recruitmentContinuation N n := by
  rw [recruitmentContinuation_eq_before N n hn]
  have hr : (0 : ℝ)<(n+1 : ℝ)/N := div_pos (by positivity) (by exact_mod_cast (Nat.zero_lt_of_lt hn))
  exact div_pos (add_pos_of_pos_of_nonneg (lt_max_of_lt_left hr)
    (mul_nonneg (Nat.cast_nonneg _) (recruitmentContinuation_nonnegative _ _))) (by positivity)

theorem recruitmentContinuation_step_antitone (N n : ℕ) :
    recruitmentContinuation N (n+1)≤recruitmentContinuation N n := by
  by_cases hn : n<N
  · rw [recruitmentContinuation_eq_before N n hn]
    apply (le_div_iff₀ (by positivity : (0 : ℝ)<n+1)).mpr
    nlinarith [le_max_right ((n+1 : ℝ)/N) (recruitmentContinuation N (n+1))]
  · rw [recruitmentContinuation_eq_after N n (by omega), recruitmentContinuation_eq_after N (n+1) (by omega)]

theorem recruitmentContinuation_antitone (N : ℕ) : Antitone (recruitmentContinuation N) :=
  antitone_nat_of_succ_le (recruitmentContinuation_step_antitone N)

theorem recruitmentContinuation_reject_first (N : ℕ) (hN : 3≤N) :
    (1 : ℝ)/N < recruitmentContinuation N 1 := by
  rw [recruitmentContinuation_eq_before N 1 (by omega)]
  have hp := recruitmentContinuation_positive N 2 (by omega)
  have hm := le_max_left ((1+1 : ℝ)/N) (recruitmentContinuation N 2)
  norm_num only [Nat.cast_one, one_add_one_eq_two, one_mul] at *
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ)<2)).mpr
  calc
    (1 : ℝ)/N*2 = 2/N := by ring
    _ < max ((2 : ℝ)/N) (recruitmentContinuation N 2) + recruitmentContinuation N 2 := lt_add_of_le_of_pos hm hp

end ProSto.Martingales
