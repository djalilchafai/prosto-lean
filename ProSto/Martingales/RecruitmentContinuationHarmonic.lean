import ProSto.Martingales.RecruitmentThreshold
import Mathlib.Algebra.BigOperators.Intervals

/-! Solving the printed continuation recursion above and below its threshold. -/
open scoped BigOperators
namespace ProSto.Martingales

theorem recruitmentContinuation_before_threshold
    (N m : ℕ) (hm : 2≤m) (hmN : m≤N)
    (hthreshold : ∀ n : ℕ, 1≤n → n≤N →
      (recruitmentContinuation N n≤(n : ℝ)/N ↔ m≤n))
    (n : ℕ) (hn : 1≤n) (hnm : n≤m-1) :
    recruitmentContinuation N n=recruitmentContinuation N (m-1) := by
  by_cases he : n=m-1
  · rw [he]
  · have hnm' : n+1<m := by omega
    have hh := (hthreshold (n+1) (by omega) (by omega)).not.mpr (Nat.not_le.mpr hnm')
    push_cast at hh
    have hrec := recruitmentContinuation_eq_before N n (by omega)
    rw [max_eq_right (le_of_not_ge hh)] at hrec
    have heq : recruitmentContinuation N n=recruitmentContinuation N (n+1) := by
      rw [hrec]
      have hp : (0 : ℝ)<n+1 := by positivity
      field_simp
      <;> ring
    exact heq.trans (recruitmentContinuation_before_threshold N m hm hmN hthreshold (n+1) (by omega) (by omega))
termination_by m-1-n
decreasing_by omega

theorem recruitmentContinuation_above_threshold
    (N m : ℕ) (hm : 2≤m) (hmN : m≤N)
    (hthreshold : ∀ n : ℕ, 1≤n → n≤N →
      (recruitmentContinuation N n≤(n : ℝ)/N ↔ m≤n))
    (n : ℕ) (hnm : m-1≤n) (hnN : n≤N) :
    recruitmentContinuation N n = (n : ℝ)/N * ∑ j ∈ Finset.Ico n N, (1 : ℝ)/j := by
  by_cases he : n=N
  · subst n
    rw [recruitmentContinuation_eq_after N N le_rfl]
    simp
  · have hn : n<N := by omega
    have hacc := (hthreshold (n+1) (by omega) (by omega)).mpr (by omega)
    push_cast at hacc
    rw [recruitmentContinuation_eq_before N n hn, max_eq_left hacc,
      recruitmentContinuation_above_threshold N m hm hmN hthreshold (n+1) (by omega) (by omega)]
    rw [Finset.sum_eq_sum_Ico_succ_bot hn]
    have hN : (N : ℝ)≠0 := by exact_mod_cast (by omega : N≠0)
    have hnn : (n : ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
    have hn1 : (n+1 : ℝ)≠0 := by positivity
    push_cast
    field_simp
    <;> ring
termination_by N-n
decreasing_by omega

end ProSto.Martingales
