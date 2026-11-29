import ProSto.Poisson.GeometricLaplaceTransform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Limit of the geometric Laplace transform

Source: `ch-poisson.tex`, proof of Lemma `geoexp`, item (i), lines 227–229.
This module formalizes the displayed limit of the final fraction from
`GeometricLaplaceTransform`. It assumes `n * p n → λ > 0` and `θ > 0`, and
uses the derivative of the exponential at zero to evaluate
`n * (1 - exp (-θ/n)) → θ`. It does not invoke a continuity theorem for
Laplace transforms or claim convergence in distribution.
-/

open Filter Topology

namespace ProSto.Poisson

private theorem tendsto_scaled_exp_difference (θ : ℝ) (hθ : 0 < θ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - Real.exp (-θ / (n : ℝ))))
      atTop (𝓝 θ) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun n : ℕ => -θ * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [mul_comm] using hn.const_mul (-θ)
  have hne : ∀ᶠ n : ℕ in atTop, -θ * (n : ℝ)⁻¹ ≠ 0 := by
    filter_upwards [Filter.eventually_atTop.2 ⟨1, fun n hn => by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
      exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hθ)) (inv_ne_zero hn0)⟩] with n hn
    exact hn
  have hxWithin : Tendsto (fun n : ℕ => -θ * (n : ℝ)⁻¹)
      atTop (𝓝[≠] (0 : ℝ)) :=
    (tendsto_nhdsWithin_iff).2 ⟨hx, by simpa using hne⟩
  have hslope := (Real.hasDerivAt_exp 0).tendsto_slope_zero.comp hxWithin
  have hratio : Tendsto (fun n : ℕ =>
      ((-θ * (n : ℝ)⁻¹)⁻¹) * (Real.exp (-θ * (n : ℝ)⁻¹) - 1))
      atTop (𝓝 1) := by
    convert hslope using 1 <;> ext n <;> simp [mul_comm, mul_assoc]
  have hmul : Tendsto (fun n : ℕ =>
      θ * (((-θ * (n : ℝ)⁻¹)⁻¹) * (Real.exp (-θ * (n : ℝ)⁻¹) - 1)))
      atTop (𝓝 θ) := by
    simpa using hratio.const_mul θ
  have hEq : (fun n : ℕ =>
      (n : ℝ) * (1 - Real.exp (-θ / (n : ℝ)))) =
      (fun n : ℕ => θ * (((-θ * (n : ℝ)⁻¹)⁻¹) *
        (Real.exp (-θ * (n : ℝ)⁻¹) - 1))) := by
    funext n
    by_cases hn : n = 0
    · simp [hn]
    · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp [hn0, ne_of_gt hθ]
      ring
  rw [hEq]
  simpa only [← hEq] using hmul

/-- The limiting fraction displayed in `ch-poisson.tex:227–229`.
The sequence is parameterized by all natural numbers; the expression at
`n = 0` is defined using real division and does not affect the limit. -/
theorem geometric_laplace_fraction_tendsto
    (p : ℕ → ℝ) (lam θ : ℝ)
    (hlam : 0 < lam) (hθ : 0 < θ)
    (_hp0 : ∀ n, 0 < p n) (_hp1 : ∀ n, p n < 1)
    (hnp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 lam)) :
    Tendsto
      (fun n : ℕ =>
        ((n : ℝ) * p n * Real.exp (-θ / (n : ℝ))) /
          ((n : ℝ) * (1 - Real.exp (-θ / (n : ℝ))) +
            (n : ℝ) * p n * Real.exp (-θ / (n : ℝ))))
      atTop (𝓝 (lam / (θ + lam))) := by
  have hninv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have harg : Tendsto (fun n : ℕ => -θ * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [mul_comm] using hninv.const_mul (-θ)
  have hexp : Tendsto (fun n : ℕ => Real.exp (-θ / (n : ℝ))) atTop (𝓝 1) := by
    have harg' : (fun n : ℕ => -θ / (n : ℝ)) =
        (fun n : ℕ => -θ * (n : ℝ)⁻¹) := by
      funext n
      ring
    exact Real.tendsto_exp_nhds_zero_nhds_one.comp harg
  have hnum : Tendsto (fun n : ℕ =>
      (n : ℝ) * p n * Real.exp (-θ / (n : ℝ))) atTop (𝓝 lam) := by
    simpa using hnp.mul hexp
  have hden0 := tendsto_scaled_exp_difference θ hθ
  have hden1 := hnum
  have hden : Tendsto (fun n : ℕ =>
      (n : ℝ) * (1 - Real.exp (-θ / (n : ℝ))) +
        (n : ℝ) * p n * Real.exp (-θ / (n : ℝ)))
      atTop (𝓝 (θ + lam)) := by
    simpa using hden0.add hden1
  have hlimne : θ + lam ≠ 0 := ne_of_gt (add_pos hθ hlam)
  exact hnum.div hden hlimne

end ProSto.Poisson
