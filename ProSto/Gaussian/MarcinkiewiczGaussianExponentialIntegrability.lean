import ProSto.Gaussian.MarcinkiewiczGaussianCauchyMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Exponential integrability derived from primitive local polynomial
characteristic data. The even moments and their Cauchy bounds are proved
before the nonnegative cosh series is integrated.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

noncomputable section
namespace ProSto.Gaussian

theorem marcinkiewiczGaussian_local_polynomial_charFun_integrable_exp
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : Polynomial ℝ)
    (hq : ∀ᶠ t : ℝ in 𝓝 0, charFun μ t = Complex.exp ((q.eval t : ℝ) : ℂ))
    (c : ℝ) : Integrable (fun x : ℝ ↦ Real.exp (c*x)) μ := by
  let R := |c| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨M, hM, hMom⟩ := marcinkiewiczGaussian_local_polynomial_cauchy_moment_bounds μ q hq R hR
  let r := (c/R)^2
  have hr0 : 0 ≤ r := sq_nonneg _
  have hr1 : r < 1 := by
    have hc : |c/R| < 1 := by
      rw [abs_div, abs_of_pos hR, div_lt_one hR]
      dsimp [R]
      linarith
    dsimp [r]
    nlinarith [sq_abs (c/R), abs_nonneg (c/R)]
  have hrnorm : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  let B : ℕ → ℝ → ℝ := fun k x ↦ (c*x)^(2*k) / (2*k).factorial
  have hBpos (k : ℕ) (x : ℝ) : 0 ≤ B k x := by
    dsimp [B]
    apply div_nonneg _ (Nat.cast_nonneg _)
    rw [pow_mul]
    positivity
  have hInt (k : ℕ) : Integrable (B k) μ := by
    have hi := (marcinkiewiczGaussian_local_polynomial_charFun_even_moments μ q hq k).const_mul
      (c^(2*k) / (2*k).factorial)
    simpa only [B, mul_pow, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hi
  have hBound (k : ℕ) : (∫ x, B k x ∂μ) ≤ M*r^k := by
    have hcoef : 0 ≤ c^(2*k) / ((2*k).factorial : ℝ) := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      rw [pow_mul]
      positivity
    have hf : ((2*k).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*k)
    calc
      (∫ x, B k x ∂μ) = (c^(2*k) / ((2*k).factorial : ℝ)) * ∫ x, x^(2*k) ∂μ := by
        simp only [B, mul_pow, div_eq_mul_inv]
        rw [integral_mul_const, integral_const_mul]
        ring
      _ ≤ (c^(2*k) / ((2*k).factorial : ℝ)) *
          (((2*k).factorial : ℝ) * M / R^(2*k)) := mul_le_mul_of_nonneg_left (hMom k) hcoef
      _ = M*r^k := by
        dsimp [r]
        rw [← pow_mul, div_pow]
        field_simp
        <;> ring
  have hGeom : Summable (fun k : ℕ ↦ M*r^k) :=
    (summable_geometric_of_norm_lt_one hrnorm).mul_left M
  have hGeomFinite : (∑' k : ℕ, ENNReal.ofReal (M*r^k)) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hM (pow_nonneg hr0 k)) hGeom]
    exact ENNReal.ofReal_ne_top
  have hseries (x : ℝ) : ENNReal.ofReal (Real.cosh (c*x)) =
      ∑' k : ℕ, ENNReal.ofReal (B k x) := by
    rw [Real.cosh_eq_tsum]
    exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hBpos k x) (Real.hasSum_cosh (c*x)).summable
  have hLin : (∫⁻ x, ENNReal.ofReal (Real.cosh (c*x)) ∂μ) ≤
      ∑' k : ℕ, ENNReal.ofReal (M*r^k) := by
    calc
      _ = ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal (B k x) ∂μ := lintegral_congr hseries
      _ = ∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (B k x) ∂μ :=
        lintegral_tsum (fun k ↦ by dsimp [B]; fun_prop)
      _ = ∑' k : ℕ, ENNReal.ofReal (∫ x, B k x ∂μ) := by
        apply tsum_congr
        intro k
        exact (ofReal_integral_eq_lintegral_ofReal (hInt k) (Eventually.of_forall (hBpos k))).symm
      _ ≤ _ := ENNReal.tsum_le_tsum (fun k ↦ ENNReal.ofReal_le_ofReal (hBound k))
  have hCosh : Integrable (fun x : ℝ ↦ Real.cosh (c*x)) μ := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)] using
      hLin.trans_lt (lt_top_iff_ne_top.mpr hGeomFinite)
  apply (hCosh.const_mul 2).mono' (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.cosh_eq]
  linarith [Real.exp_pos (-(c*x))]

theorem marcinkiewiczGaussian_symmetrized_integrable_exp
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : Polynomial ℝ)
    (hp : ∀ᶠ t : ℝ in 𝓝 0, Real.log ‖charFun μ t‖ = p.eval t) (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (c*x)) (marcinkiewiczGaussian_symmetrizedLaw μ) := by
  apply marcinkiewiczGaussian_local_polynomial_charFun_integrable_exp
    (marcinkiewiczGaussian_symmetrizedLaw μ) (Polynomial.C 2 * p)
  · simpa only [Polynomial.eval_mul, Polynomial.eval_C] using
      marcinkiewiczGaussian_symmetrized_local_polynomial_charFun μ p hp

end ProSto.Gaussian
