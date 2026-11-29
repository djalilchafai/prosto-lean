import ProSto.Gaussian.MarcinkiewiczGaussianMomentRecovery
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! All actual even moments of the symmetrized law are derived from the
primitive local polynomial logarithmic-modulus assumption. This is a moment
recovery stage; Gaussianity and the full Marcinkiewicz theorem remain separate.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ContDiff

noncomputable section
namespace ProSto.Gaussian

theorem marcinkiewiczGaussian_local_polynomial_charFun_even_moments
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : Polynomial ℝ)
    (hq : ∀ᶠ t : ℝ in 𝓝 0, charFun μ t = Complex.exp ((q.eval t : ℝ) : ℂ))
    (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ (2*k)) μ := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (q.eval t)
  have hf : ContDiff ℝ ∞ f := by
    exact Real.contDiff_exp.comp (by simpa using! q.contDiff_aeval ∞)
  have hderiv (j : ℕ) (x : ℝ) :
      HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j+1) f x) x := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) x).hasDerivAt
  have hcont (j : ℕ) : Continuous (iteratedDeriv j f) :=
    hf.continuous_iteratedDeriv j (by simp)
  have heq : (fun t ↦ (charFun μ t).re) =ᶠ[𝓝 0] iteratedDeriv 0 f := by
    filter_upwards [hq] with t ht
    have he := congrArg Complex.re ht
    simpa only [iteratedDeriv_zero, f, ← Complex.ofReal_exp, Complex.ofReal_re] using he
  exact marcinkiewiczGaussian_even_moments_of_local_smooth_charFun μ
    (fun j ↦ iteratedDeriv j f) hderiv hcont heq k

theorem marcinkiewiczGaussian_symmetrized_even_moments
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : Polynomial ℝ)
    (hp : ∀ᶠ t : ℝ in 𝓝 0, Real.log ‖charFun μ t‖ = p.eval t)
    (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ (2*k)) (marcinkiewiczGaussian_symmetrizedLaw μ) := by
  apply marcinkiewiczGaussian_local_polynomial_charFun_even_moments
    (marcinkiewiczGaussian_symmetrizedLaw μ) (Polynomial.C 2 * p)
  · simpa only [Polynomial.eval_mul, Polynomial.eval_C] using
      marcinkiewiczGaussian_symmetrized_local_polynomial_charFun μ p hp

end ProSto.Gaussian
