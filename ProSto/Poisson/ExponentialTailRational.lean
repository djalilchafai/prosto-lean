import Mathlib

/-!
# Multiplicative tails and the exponential memorylessness proof

Source: `ch-poisson.tex`, proof of Lemma `expmem`, lines 178–185. The source
first obtains the power formula at integers, then at positive rationals, and
extends it to real times by right-continuity. This module formalizes those
steps and converts the power law to an exponential tail. Positivity,
continuity, and convergence of the survival tail to zero are explicit
hypotheses or are established in companion modules; deriving every such
property from a probability measure and identifying the full law remain
separate.
-/

namespace ProSto.Poisson.ExponentialTailRational

open Filter Topology

/-- The exponential rate selected by the multiplicative survival tail. -/
noncomputable def exponentialRate (G : ℝ → ℝ) : ℝ := -Real.log (G 1)

/-- Multiplicativity gives the source's integer-time power formula. -/
theorem tail_nat_eq_pow_one
    (G : ℝ → ℝ)
    (G_zero : G 0 = 1)
    (G_mul : ∀ s t, 0 ≤ s → 0 ≤ t → G (s + t) = G s * G t)
    (n : ℕ) : G n = G 1 ^ n := by
  induction n with
  | zero => simp [G_zero]
  | succ n ih =>
      rw [Nat.cast_succ, G_mul (n : ℝ) 1 (by positivity) (by norm_num)]
      rw [ih, pow_succ]

/-- At nonnegative rational times, the multiplicative tail is the real power
of its value at time one. We state rationals as `m / n` with natural
numerator and positive natural denominator, matching the source's `a / b`
argument. -/
theorem tail_rational_eq_rpow_one
    (G : ℝ → ℝ)
    (G_pos : ∀ t, 0 ≤ t → 0 < G t)
    (G_zero : G 0 = 1)
    (G_mul : ∀ s t, 0 ≤ s → 0 ≤ t → G (s + t) = G s * G t)
    (m n : ℕ) (hn : 0 < n) :
    G ((m : ℝ) / n) = G 1 ^ ((m : ℝ) / n) := by
  let x : ℝ := (m : ℝ) / n
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have h_iter : ∀ (k : ℕ) (y : ℝ), 0 ≤ y → G ((k : ℝ) * y) = G y ^ k := by
    intro k
    induction k with
    | zero =>
        intro y hy
        simp [G_zero]
    | succ k ih =>
        intro y hy
        rw [Nat.cast_succ, add_mul]
        simp only [one_mul]
        have hk : 0 ≤ (k : ℝ) * y := mul_nonneg (by positivity) hy
        rw [G_mul ((k : ℝ) * y) y hk hy, ih y hy, pow_succ]
  have hn_real : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hnx : (n : ℝ) * x = (m : ℝ) := by
    dsimp [x]
    field_simp
  have hxn : x * (n : ℝ) = (m : ℝ) := by rw [mul_comm, hnx]
  have h_power : G x ^ n = G 1 ^ m := by
    rw [← h_iter n x hx, hnx, tail_nat_eq_pow_one G G_zero G_mul m]
  have h_rpow : (G 1 ^ x) ^ n = G 1 ^ m := by
    rw [← Real.rpow_mul_natCast (le_of_lt (G_pos 1 (by norm_num))) x n,
      hxn, Real.rpow_natCast]
  change G x = G 1 ^ x
  exact (pow_left_inj₀ (G_pos x hx).le
    (Real.rpow_pos_of_pos (G_pos 1 (by norm_num)) x).le (Nat.ne_of_gt hn)).mp
    (h_power.trans h_rpow.symm)

/-- The final passage in the source proof: right-continuity extends the
rational-time formula to every nonnegative real time. A sequence of rational
times is chosen strictly above `t`, in intervals of width `1/(n+1)`, as in the
text's approximation from the right. -/
theorem tail_eq_rpow_one_of_rightContinuous
    (G : ℝ → ℝ)
    (G_pos : ∀ t, 0 ≤ t → 0 < G t)
    (rational_formula : ∀ q : ℚ, 0 ≤ (q : ℝ) → G q = G 1 ^ (q : ℝ))
    (right_continuous : ∀ t, 0 ≤ t →
      Filter.Tendsto G (𝓝[Set.Ioi t] t) (𝓝 (G t))) :
    ∀ t, 0 ≤ t → G t = G 1 ^ t := by
  classical
  intro t ht
  let q : ℕ → ℚ := fun n => Classical.choose
    (exists_rat_btwn (show t < t + 1 / ((n : ℝ) + 1) by
      have hn : 0 < (n : ℝ) + 1 := by positivity
      exact lt_add_of_pos_right t (one_div_pos.mpr hn)))
  have q_bounds (n : ℕ) : t < (q n : ℝ) ∧
      (q n : ℝ) < t + 1 / ((n : ℝ) + 1) := by
    exact Classical.choose_spec
      (exists_rat_btwn (show t < t + 1 / ((n : ℝ) + 1) by
        have hn : 0 < (n : ℝ) + 1 := by positivity
        exact lt_add_of_pos_right t (one_div_pos.mpr hn)))
  have hwidth : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
      atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hupper : Filter.Tendsto (fun n : ℕ => t + 1 / ((n : ℝ) + 1))
      atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.add hwidth
  have hq : Filter.Tendsto (fun n : ℕ => (q n : ℝ)) atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hupper
      (fun n => (q_bounds n).1.le)
      (fun n => (q_bounds n).2.le)
  have hq_right : Filter.Tendsto (fun n : ℕ => (q n : ℝ)) atTop
      (𝓝[Set.Ioi t] t) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hq, Filter.Eventually.of_forall fun n => (q_bounds n).1⟩
  have hG_lim : Filter.Tendsto (fun n : ℕ => G (q n)) atTop (𝓝 (G t)) := by
    convert (right_continuous t ht).comp hq_right using 1
    rfl
  have hpow_lim : Filter.Tendsto (fun n : ℕ => G 1 ^ (q n : ℝ))
      atTop (𝓝 (G 1 ^ t)) := by
    exact (Real.continuous_const_rpow (ne_of_gt (G_pos 1 (by norm_num)))
      |>.tendsto t).comp hq
  have hG_eq_pow : (fun n : ℕ => G (q n)) =
      fun n => G 1 ^ (q n : ℝ) := by
    funext n
    exact rational_formula (q n) (le_trans ht (q_bounds n).1.le)
  rw [← hG_eq_pow] at hpow_lim
  exact tendsto_nhds_unique hG_lim hpow_lim

/-- Convert the `m / n` statement into a formula for every nonnegative
rational, using the numerator and positive denominator representation of `q`. -/
theorem tail_rational_formula
    (G : ℝ → ℝ)
    (G_pos : ∀ t, 0 ≤ t → 0 < G t)
    (G_zero : G 0 = 1)
    (G_mul : ∀ s t, 0 ≤ s → 0 ≤ t → G (s + t) = G s * G t) :
    ∀ q : ℚ, 0 ≤ (q : ℝ) → G q = G 1 ^ (q : ℝ) := by
  intro q hq
  have hq_rat : 0 ≤ q := by exact_mod_cast hq
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq_rat
  have hnum_abs : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum
  have hnum_rat : ((q.num.natAbs : ℤ) : ℚ) = q.num := by exact_mod_cast hnum_abs
  have hq_as_nat : q = (q.num.natAbs : ℚ) / q.den := by
    calc
      q = (q.num : ℚ) / q.den := (Rat.num_div_den q).symm
      _ = (q.num.natAbs : ℚ) / q.den := by rw [← hnum_rat]; rfl
  have hq_real : (q : ℝ) = (q.num.natAbs : ℝ) / q.den := by
    simpa using congrArg (fun z : ℚ => (z : ℝ)) hq_as_nat
  have hden : 0 < q.den := q.den_pos
  have h := tail_rational_eq_rpow_one G G_pos G_zero G_mul
    q.num.natAbs q.den hden
  rw [← hq_real] at h
  exact h

/-- The source's full multiplicative-tail step: positivity and the functional
equation give the rational formula; right-continuity then gives the power law
for every nonnegative real time. -/
theorem tail_eq_rpow_one_of_multiplicative_rightContinuous
    (G : ℝ → ℝ)
    (G_pos : ∀ t, 0 ≤ t → 0 < G t)
    (G_zero : G 0 = 1)
    (G_mul : ∀ s t, 0 ≤ s → 0 ≤ t → G (s + t) = G s * G t)
    (right_continuous : ∀ t, 0 ≤ t →
      Filter.Tendsto G (𝓝[Set.Ioi t] t) (𝓝 (G t))) :
    ∀ t, 0 ≤ t → G t = G 1 ^ t := by
  exact tail_eq_rpow_one_of_rightContinuous G G_pos
    (tail_rational_formula G G_pos G_zero G_mul) right_continuous

/-- A positive multiplicative tail that tends to zero has a parameter
`λ = -log(G 1) > 0`, and the power formula is the exponential tail
`exp(-λ t)`. The limit-to-zero hypothesis is explicit here; in the source it
comes from continuity from above for the tail events. -/
theorem exponential_tail_of_power_law_and_vanishing
    (G : ℝ → ℝ)
    (G_pos : ∀ t, 0 ≤ t → 0 < G t)
    (power_law : ∀ t, 0 ≤ t → G t = G 1 ^ t)
    (tail_tends_to_zero : Filter.Tendsto G atTop (𝓝 0)) :
    0 < exponentialRate G ∧
      ∀ t, 0 ≤ t → G t = Real.exp (-exponentialRate G * t) := by
  have eventually_below_one : ∀ᶠ x : ℝ in atTop, G x < 1 := by
    filter_upwards [tail_tends_to_zero.eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx
    simpa using hx
  have eventually_nonnegative : ∀ᶠ x : ℝ in atTop, 0 ≤ x :=
    eventually_ge_atTop 0
  obtain ⟨x, hx_tail, hx_nonneg⟩ :=
    (eventually_below_one.and eventually_nonnegative).exists
  have base_lt_one : G 1 < 1 := by
    by_contra h
    have hbase : 1 ≤ G 1 := le_of_not_gt h
    have hx_power : 1 ≤ G 1 ^ x := Real.one_le_rpow hbase hx_nonneg
    have hx_G : 1 ≤ G x := by rw [power_law x hx_nonneg]; exact hx_power
    exact (not_lt_of_ge hx_G) hx_tail
  have log_lt_zero : Real.log (G 1) < 0 :=
    Real.log_neg (G_pos 1 (by norm_num)) base_lt_one
  have rate_positive : 0 < exponentialRate G := by
    dsimp [exponentialRate]
    linarith
  refine ⟨rate_positive, ?_⟩
  intro t ht
  calc
    G t = G 1 ^ t := power_law t ht
    _ = Real.exp (Real.log (G 1) * t) :=
      Real.rpow_def_of_pos (G_pos 1 (by norm_num)) t
    _ = Real.exp (-exponentialRate G * t) := by
      congr 1
      dsimp [exponentialRate]
      ring

end ProSto.Poisson.ExponentialTailRational
