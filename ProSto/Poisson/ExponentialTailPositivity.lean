import Mathlib

/-!
# Positivity of the survival tails in the exponential memorylessness proof

Source: `ch-poisson.tex`, proof of Lemma `expmem`, lines 176–179. Right-
continuity at zero first supplies a small positive time with positive tail.
The source then bounds any later tail below by a positive integer power, using
monotonicity and multiplicativity.
-/

open Filter Set Topology

namespace ProSto.Poisson.ExponentialTailPositivity

/-- A positive tail at zero, right-continuity there, monotonicity, and the
multiplicative tail identity imply that every nonnegative-time tail is
positive. The proof follows the small-ε and integer-multiple argument in the
course. -/
theorem positive_tail_of_rightContinuous_zero
    (G : ℝ → ℝ)
    (G_zero_pos : 0 < G 0)
    (G_mul : ∀ s t, 0 ≤ s → 0 ≤ t → G (s + t) = G s * G t)
    (G_antitone : ∀ s t, 0 ≤ s → s ≤ t → G t ≤ G s)
    (G_rightContinuous_zero : Filter.Tendsto G (𝓝[Set.Ioi 0] 0) (𝓝 (G 0))) :
    ∀ t, 0 ≤ t → 0 < G t := by
  have hsmall_eventually : ∀ᶠ x in 𝓝[Set.Ioi 0] 0, G 0 / 2 < G x :=
    G_rightContinuous_zero.eventually (Ioi_mem_nhds (by linarith))
  have hdomain_eventually : ∀ᶠ x in 𝓝[Set.Ioi 0] 0, x ∈ Ioi (0 : ℝ) :=
    eventually_mem_nhdsWithin
  obtain ⟨ε, hε_tail, hε_pos⟩ := (hsmall_eventually.and hdomain_eventually).exists
  change 0 < ε at hε_pos
  have hε_tail_pos : 0 < G ε := lt_trans (by linarith) hε_tail
  have hG_zero : G 0 = 1 := by
    have hmul_zero := G_mul 0 0 le_rfl le_rfl
    have hsquare : G 0 = G 0 * G 0 := by simpa using hmul_zero
    have hfactor : G 0 * (G 0 - 1) = 0 := by nlinarith [hsquare]
    rcases mul_eq_zero.mp hfactor with hzero | hone
    · exact False.elim ((ne_of_gt G_zero_pos) hzero)
    · linarith
  have hiter : ∀ n : ℕ, G ((n : ℝ) * ε) = G ε ^ n := by
    intro n
    induction n with
    | zero => simp [hG_zero]
    | succ n ih =>
        have harg : ((n + 1 : ℕ) : ℝ) * ε = (n : ℝ) * ε + ε := by
          push_cast
          ring
        rw [harg, G_mul ((n : ℝ) * ε) ε (mul_nonneg (by positivity) (le_of_lt hε_pos))
          (le_of_lt hε_pos), ih, pow_succ]
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / ε)
  have hn_pos : 0 < n := by
    have hratio : 0 ≤ t / ε := div_nonneg ht (le_of_lt hε_pos)
    have hn_real : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt hratio hn
    exact_mod_cast hn_real
  have htime : t < (n : ℝ) * ε := by
    calc
      t = (t / ε) * ε := by rw [div_mul_cancel₀ t (ne_of_gt hε_pos)]
      _ < (n : ℝ) * ε := mul_lt_mul_of_pos_right hn hε_pos
  have htail_le : G ((n : ℝ) * ε) ≤ G t :=
    G_antitone t ((n : ℝ) * ε) ht htime.le
  rw [hiter n] at htail_le
  exact lt_of_lt_of_le (pow_pos hε_tail_pos n) htail_le

end ProSto.Poisson.ExponentialTailPositivity
