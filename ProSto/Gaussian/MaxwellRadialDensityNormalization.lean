import ProSto.Gaussian.MaxwellRadialAffineProfile
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Normalizing Maxwell's radial exponential profile

Source: `ch-gaussiennes.tex:418–420`. Once the smooth-density argument has
shown `f(x)=exp(a |x|²+b)`, the course integrates the product profile, deduces
its normalizing constant, and identifies the isotropic Gaussian scale. This
module carries out the finite-product integral calculation. The preceding
source argument supplies `a<0`; it is kept as an explicit premise here.
-/

open MeasureTheory

namespace ProSto.Gaussian

/-- Fubini and the one-dimensional Gaussian integral evaluate the integral of
the exponential quadratic profile in the source's smooth Maxwell argument. -/
theorem maxwell_radial_profile_integral
    {n : ℕ} (a b : ℝ) :
    ∫ x : Fin n → ℝ, Real.exp (a * (∑ i : Fin n, (x i) ^ 2) + b) =
      Real.exp b * (Real.sqrt (Real.pi / (-a))) ^ n := by
  have hEq : (fun x : Fin n → ℝ => Real.exp
      (a * (∑ i : Fin n, (x i) ^ 2) + b)) =
      fun x => Real.exp b * ∏ i : Fin n, Real.exp (a * (x i) ^ 2) := by
    funext x
    calc
      Real.exp (a * (∑ i : Fin n, (x i) ^ 2) + b) =
          Real.exp (b + ∑ i : Fin n, a * (x i) ^ 2) := by
            congr 1
            rw [Finset.mul_sum]
            ring_nf
      _ = Real.exp b * ∏ i : Fin n, Real.exp (a * (x i) ^ 2) := by
            rw [Real.exp_add, Real.exp_sum]
  have hFubini :
      (∫ x : Fin n → ℝ, ∏ i : Fin n, Real.exp (a * (x i) ^ 2)) =
        ∏ i : Fin n, ∫ y : ℝ, Real.exp (a * y ^ 2) :=
    integral_fintype_prod_volume_eq_prod (fun _ : Fin n => fun y : ℝ =>
      Real.exp (a * y ^ 2))
  have h1d (i : Fin n) : ∫ y : ℝ, Real.exp (a * y ^ 2) =
      Real.sqrt (Real.pi / (-a)) := by
    convert integral_gaussian (-a) using 1
    congr 1
    ring_nf
  rw [hEq, integral_const_mul, hFubini]
  have hprod : (∏ i : Fin n, ∫ y : ℝ, Real.exp (a * y ^ 2)) =
      ∏ _ : Fin n, Real.sqrt (Real.pi / (-a)) :=
    Finset.prod_congr rfl fun i _ => h1d i
  rw [hprod, Finset.prod_const, Finset.card_univ]
  simp

/-- The normalizing constant of an integrable radial exponential profile is
the one printed in the Maxwell proof. The negativity of `a` is the preceding
source conclusion and is explicit in this substep. -/
theorem maxwell_radial_profile_normalization
    {n : ℕ} (a b : ℝ) (ha : a < 0)
    (hMass : ∫ x : Fin n → ℝ,
      Real.exp (a * (∑ i : Fin n, (x i) ^ 2) + b) = 1) :
    Real.exp b = ((-a / Real.pi) ^ ((n : ℝ) / 2)) := by
  have hq : 0 < Real.sqrt (Real.pi / (-a)) := by
    apply Real.sqrt_pos.2
    exact div_pos Real.pi_pos (neg_pos.mpr ha)
  have hIntegral := maxwell_radial_profile_integral (n := n) a b
  rw [hIntegral] at hMass
  have hq2 : Real.sqrt (Real.pi / (-a)) ^ n ≠ 0 :=
    pow_ne_zero _ hq.ne'
  have hconst : Real.exp b = (Real.sqrt (Real.pi / (-a)) ^ n)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hq2).2
    exact hMass
  rw [hconst]
  rw [Real.sqrt_eq_rpow]
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul (le_of_lt (div_pos Real.pi_pos (neg_pos.mpr ha)))]
  have hpos : 0 < -a / Real.pi := div_pos (neg_pos.mpr ha) Real.pi_pos
  calc
    ((Real.pi / (-a)) ^ ((1 / 2 : ℝ) * (n : ℝ)))⁻¹ =
        ((Real.pi / (-a)) ^ ((n : ℝ) / 2))⁻¹ := by
      congr 2
      ring
    _ = (Real.pi ^ ((n : ℝ) / 2) / (-a) ^ ((n : ℝ) / 2))⁻¹ := by
        rw [Real.div_rpow (le_of_lt Real.pi_pos) (le_of_lt (neg_pos.mpr ha))]
    _ = (-a) ^ ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2) := by rw [inv_div]
    _ = ((-a) / Real.pi) ^ ((n : ℝ) / 2) := by
        rw [Real.div_rpow (le_of_lt (neg_pos.mpr ha)) (le_of_lt Real.pi_pos)]

end ProSto.Gaussian
