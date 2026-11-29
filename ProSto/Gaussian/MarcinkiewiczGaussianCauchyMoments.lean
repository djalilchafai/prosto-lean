import ProSto.Gaussian.MarcinkiewiczGaussianLocalPolynomialMoments
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Actual moments recovered from local polynomial characteristic data obey
Cauchy bounds at every radius of the associated entire polynomial exponential.
-/

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped Topology ENNReal

noncomputable section
namespace ProSto.Gaussian

theorem marcinkiewiczGaussian_memLp_of_even_moments
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hMom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ (2*k)) μ) (n : ℕ) :
    MemLp (id : ℝ → ℝ) n μ := by
  have hp : ((2*(n+1) : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have hbig : MemLp (id : ℝ → ℝ) (2*(n+1) : ℕ) μ := by
    apply (integrable_norm_rpow_iff measurable_id.aestronglyMeasurable hp
      (ENNReal.natCast_ne_top (2*(n+1)))).mp
    convert hMom (n+1) using 1
    funext x
    simp only [id_eq, ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs,
      pow_mul, sq_abs]
  exact hbig.mono_exponent (by exact_mod_cast (show n ≤ 2*(n+1) by omega))

theorem marcinkiewiczGaussian_iteratedDeriv_real_restriction
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) (n : ℕ) :
    ∀ x : ℝ, iteratedDeriv n (fun t : ℝ ↦ G t) x = iteratedDeriv n G x := by
  have hd (j : ℕ) : Differentiable ℂ (iteratedDeriv j G) := by
    induction j with
    | zero => exact hG
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  induction n with
  | zero => exact fun _ ↦ rfl
  | succ n ih =>
    have heq : iteratedDeriv n (fun t : ℝ ↦ G t) = fun t : ℝ ↦ iteratedDeriv n G t := funext ih
    intro x
    rw [iteratedDeriv_succ, heq, iteratedDeriv_succ]
    exact ((hd n (x : ℂ)).hasDerivAt.comp_ofReal).deriv

theorem marcinkiewiczGaussian_even_moment_eq_norm_derivative
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {G : ℂ → ℂ} (hG : Differentiable ℂ G)
    (heq : charFun μ =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ G t)
    (k : ℕ) (hLp : MemLp (id : ℝ → ℝ) (2*k : ℕ) μ) :
    (∫ x, x ^ (2*k) ∂μ) = ‖iteratedDeriv (2*k) G 0‖ := by
  have hder := heq.iteratedDeriv_eq (2*k)
  rw [iteratedDeriv_charFun_zero hLp,
    marcinkiewiczGaussian_iteratedDeriv_real_restriction hG] at hder
  have hn := congrArg norm hder
  have hnonneg : 0 ≤ ∫ x : ℝ, x ^ (2*k) ∂μ := integral_nonneg fun x ↦ by rw [pow_mul]; positivity
  simpa only [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg, Complex.ofReal_zero] using hn

def marcinkiewiczGaussianPolynomialExponential (q : Polynomial ℝ) (z : ℂ) : ℂ :=
  Complex.exp (q.aeval z)

theorem marcinkiewiczGaussianPolynomialExponential_entire (q : Polynomial ℝ) :
    Differentiable ℂ (marcinkiewiczGaussianPolynomialExponential q) :=
  Complex.differentiable_exp.comp q.differentiable_aeval

theorem marcinkiewiczGaussianPolynomialExponential_real (q : Polynomial ℝ) (t : ℝ) :
    marcinkiewiczGaussianPolynomialExponential q t = Complex.exp ((q.eval t : ℝ) : ℂ) := by
  unfold marcinkiewiczGaussianPolynomialExponential
  congr 1
  exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval t q

theorem marcinkiewiczGaussian_local_polynomial_cauchy_moment_bounds
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : Polynomial ℝ)
    (hq : ∀ᶠ t : ℝ in 𝓝 0, charFun μ t = Complex.exp ((q.eval t : ℝ) : ℂ))
    (R : ℝ) (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ,
      (∫ x, x ^ (2*k) ∂μ) ≤ ((2*k).factorial : ℝ) * M / R ^ (2*k) := by
  let G := marcinkiewiczGaussianPolynomialExponential q
  have hG : Differentiable ℂ G := marcinkiewiczGaussianPolynomialExponential_entire q
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hG.continuous.continuousOn
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound (z : ℂ) (hz : z ∈ sphere 0 R) : ‖G z‖ ≤ M := (hC z hz).trans (le_max_left _ _)
  have hlocal : charFun μ =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ G t := by
    filter_upwards [hq] with t ht
    exact ht.trans (marcinkiewiczGaussianPolynomialExponential_real q t).symm
  refine ⟨M, hM, fun k ↦ ?_⟩
  have hLp := marcinkiewiczGaussian_memLp_of_even_moments μ
    (marcinkiewiczGaussian_local_polynomial_charFun_even_moments μ q hq) (2*k)
  rw [marcinkiewiczGaussian_even_moment_eq_norm_derivative μ hG hlocal k hLp]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (2*k) hR hG.diffContOnCl hbound

end ProSto.Gaussian
