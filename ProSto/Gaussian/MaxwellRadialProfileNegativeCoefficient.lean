import ProSto.Gaussian.MaxwellRadialDensityNormalization
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrability forces a negative quadratic coefficient in Maxwell's proof

Source: `ch-gaussiennes.tex:424`. Once the smooth radial density has the form
`exp(a |x|²+b)`, the text uses its finite mass to conclude `a<0`. If `a≥0`,
the profile is bounded below on all of `ℝⁿ` by the positive constant `exp b`,
whose integral is infinite as soon as `n` is nonzero. This module proves that
contradiction from the integrability and mass-one consequences of being a
density; it does not use the Gaussian integral or assume the sign of `a`.
-/

open MeasureTheory

namespace ProSto.Gaussian

/-- A mass-one integrable radial exponential profile on a positive-dimensional
Euclidean product cannot have a nonnegative quadratic coefficient. -/
theorem maxwell_radial_profile_quadratic_coefficient_neg
    {n : ℕ} (hn : 2 ≤ n) (a b : ℝ)
    (hIntegrable : Integrable
      (fun x : Fin n → ℝ =>
        Real.exp (a * (∑ i : Fin n, (x i) ^ 2) + b)) volume)
    (hMass : ∫ x : Fin n → ℝ,
      Real.exp (a * (∑ i : Fin n, (x i) ^ 2) + b) = 1) :
    a < 0 := by
  by_contra ha
  have ha_nonneg : 0 ≤ a := le_of_not_gt ha
  have hProfileNonneg : 0 ≤ᵐ[volume] fun x : Fin n → ℝ =>
      Real.exp (a * (∑ i : Fin n, (x i) ^ 2) + b) :=
    Filter.Eventually.of_forall fun x => Real.exp_nonneg _
  have hProfileLin :
      ∫⁻ x : Fin n → ℝ,
        ENNReal.ofReal (Real.exp (a * (∑ i : Fin n, (x i) ^ 2) + b)) ∂volume = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hIntegrable hProfileNonneg
    rw [hMass] at h
    simpa using h.symm
  have hVolume : volume (Set.univ : Set (Fin n → ℝ)) = ⊤ := by
    rw [volume_pi, Measure.pi_univ]
    have hn0 : n ≠ 0 := by omega
    simp [hn0]
  have hConstant :
      ∫⁻ _ : Fin n → ℝ, ENNReal.ofReal (Real.exp b) ∂volume =
        ⊤ := by
    rw [lintegral_const, hVolume]
    simp [Real.exp_pos b]
  have hPointwise (x : Fin n → ℝ) :
      ENNReal.ofReal (Real.exp b) ≤
        ENNReal.ofReal (Real.exp (a * (∑ i : Fin n, (x i) ^ 2) + b)) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hsum : 0 ≤ ∑ i : Fin n, (x i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    nlinarith
  have hInfLeOne : (⊤ : ENNReal) ≤ 1 := by
    calc
      ⊤ = ∫⁻ _ : Fin n → ℝ, ENNReal.ofReal (Real.exp b) ∂volume :=
        hConstant.symm
      _ ≤ ∫⁻ x : Fin n → ℝ,
          ENNReal.ofReal (Real.exp (a * (∑ i : Fin n, (x i) ^ 2) + b)) ∂volume :=
        lintegral_mono hPointwise
      _ = 1 := hProfileLin
  exact (not_le_of_gt (by norm_num : (1 : ENNReal) < ⊤)) hInfLeOne

end ProSto.Gaussian
