import Mathlib.Probability.Distributions.Geometric

/-!
# Laplace transform of a rescaled geometric waiting time

Source: `ch-poisson.tex`, proof of Lemma `geoexp`, item (i), lines 220–227.
For `X ~ Geo_{ℕ*}(p)`, the text sums the displayed series for
`E(exp(-θ X/N))`, evaluates it as a geometric series, then multiplies numerator
and denominator by `N`. Here the positive-integer geometric law is represented
as the successor pushforward of Mathlib's zero-based `geometricMeasure`.
This module formalizes only that exact calculation; it does not take the limit
as `N → ∞` or prove convergence in distribution.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Poisson

/-- The Laplace transform series for the positive-integer geometric law,
evaluated exactly as in `ch-poisson.tex:220–227`. -/
theorem laplace_transform_scaled_geometric
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (N : ℕ) (hN : 0 < N) (θ : ℝ) (hθ : 0 < θ) :
    (∫ k, Real.exp (-θ * ((k : ℝ) / N)) ∂
      Measure.map Nat.succ (geometricMeasure
        ⟨p, by constructor <;> linarith⟩)) =
      (p * Real.exp (-θ / N)) /
        (1 - Real.exp (-θ / N) * (1 - p)) := by
  let pI : unitInterval := ⟨p, by constructor <;> linarith⟩
  have hpI : pI ≠ 0 := by
    intro h
    have : (pI : ℝ) = 0 := congrArg Subtype.val h
    exact (ne_of_gt hp0) (by simpa [pI] using this)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hθN : 0 < θ / (N : ℝ) := div_pos hθ hNreal
  have hnegArg : -θ / (N : ℝ) = -(θ / (N : ℝ)) := by ring
  have he : Real.exp (-θ / (N : ℝ)) < 1 :=
    by rw [hnegArg]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθN)
  have hq0 : 0 ≤ (1 - p) * Real.exp (-θ / (N : ℝ)) :=
    mul_nonneg (by linarith) (Real.exp_nonneg _)
  have hq1 : (1 - p) * Real.exp (-θ / (N : ℝ)) < 1 := by
    calc
      (1 - p) * Real.exp (-θ / (N : ℝ)) ≤ Real.exp (-θ / (N : ℝ)) :=
        mul_le_of_le_one_left (Real.exp_nonneg _) (by linarith : 1 - p ≤ 1)
      _ < 1 := he
  have hmap_integral :
      (∫ k, Real.exp (-θ * ((k : ℝ) / N)) ∂
        Measure.map Nat.succ (geometricMeasure pI)) =
        ∫ k : ℕ, Real.exp (-θ * (((k : ℝ) + 1) / N)) ∂geometricMeasure pI := by
    rw [MeasureTheory.integral_map (by fun_prop) (by fun_prop)]
    congr 1
    funext k
    simp [Nat.cast_succ]
  rw [hmap_integral, ProbabilityTheory.integral_geometricMeasure hpI]
  let q : ℝ := (1 - p) * Real.exp (-θ / (N : ℝ))
  have hsum : Summable (fun k : ℕ => q ^ k) :=
    summable_geometric_of_lt_one (by dsimp [q]; exact hq0) (by dsimp [q]; exact hq1)
  have hseries (k : ℕ) :
      ((1 - p) ^ k * p) * Real.exp (-θ * (((k : ℝ) + 1) / N)) =
        (p * Real.exp (-θ / (N : ℝ))) * q ^ k := by
    have harg :
        -θ * (((k : ℝ) + 1) / N) = -θ / N + (k : ℝ) * (-θ / N) := by
      field_simp
      ring
    rw [harg, Real.exp_add]
    have hpow : Real.exp ((k : ℝ) * (-θ / N)) = Real.exp (-θ / N) ^ k := by
      rw [Real.exp_natCast_mul]
    rw [hpow]
    dsimp [q]
    rw [mul_pow]
    ring
  calc
    (∑' k : ℕ, ((1 - p) ^ k * p) * Real.exp (-θ * (((k : ℝ) + 1) / N)))
        = ∑' k : ℕ, (p * Real.exp (-θ / (N : ℝ))) * q ^ k := by
            apply tsum_congr
            intro k
            exact hseries k
    _ = (p * Real.exp (-θ / (N : ℝ))) * ∑' k : ℕ, q ^ k := tsum_mul_left
    _ = (p * Real.exp (-θ / (N : ℝ))) / (1 - q) := by
          rw [tsum_geometric_of_lt_one (by dsimp [q]; exact hq0)
            (by dsimp [q]; exact hq1)]
          simp [div_eq_mul_inv]
    _ = (p * Real.exp (-θ / N)) /
        (1 - Real.exp (-θ / N) * (1 - p)) := by
          congr 1
          dsimp [q]
          ring

/-- The same transform after multiplying the numerator and denominator by
`N`, matching the final fraction displayed before the limit in
`ch-poisson.tex:224–227`. -/
theorem laplace_transform_scaled_geometric_mul_denominator
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (N : ℕ) (hN : 0 < N) (θ : ℝ) (hθ : 0 < θ) :
    (∫ k, Real.exp (-θ * ((k : ℝ) / N)) ∂
      Measure.map Nat.succ (geometricMeasure
        ⟨p, by constructor <;> linarith⟩)) =
      ((N : ℝ) * p * Real.exp (-θ / N)) /
        ((N : ℝ) * (1 - Real.exp (-θ / N)) +
          (N : ℝ) * p * Real.exp (-θ / N)) := by
  rw [laplace_transform_scaled_geometric p hp0 hp1 N hN θ hθ]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hden : 1 - Real.exp (-θ / (N : ℝ)) * (1 - p) ≠ 0 := by
    have hnegArg : -θ / (N : ℝ) = -(θ / (N : ℝ)) := by ring
    have he : Real.exp (-θ / (N : ℝ)) < 1 := by
      rw [hnegArg]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hθ hNreal))
    have hprod : Real.exp (-θ / (N : ℝ)) * (1 - p) < 1 := by
      calc
        Real.exp (-θ / (N : ℝ)) * (1 - p) ≤ Real.exp (-θ / (N : ℝ)) :=
          mul_le_of_le_one_right (Real.exp_nonneg _) (by linarith : 1 - p ≤ 1)
        _ < 1 := he
    linarith
  field_simp [hden, hN']
  ring

end ProSto.Poisson
