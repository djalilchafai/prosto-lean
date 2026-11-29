import ProSto.Gaussian.MarcinkiewiczGaussianEntirePolynomialMGF
import ProSto.Gaussian.MarcinkiewiczGaussianPolynomialDegree
import ProSto.Gaussian.CramerGaussianLawIdentification

/-! A genuine local polynomial characteristic-function characterization.
The measure's moments, entire extension and polynomial degree restriction
are all derived from its probability law and local identity.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section
namespace ProSto.Gaussian

theorem marcinkiewiczGaussian_local_polynomial_charFun_isGaussian
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : Polynomial ℝ)
    (hq : ∀ᶠ t : ℝ in 𝓝 0, charFun μ t = Complex.exp ((q.eval t : ℝ) : ℂ)) :
    IsGaussian μ := by
  have h0 : q.eval 0 = 0 := by
    have hh := congrArg norm hq.self_of_nhds
    have he : Real.exp (q.eval 0) = 1 := by simpa [Complex.norm_exp] using hh.symm
    exact Real.exp_injective (he.trans Real.exp_zero.symm)
  have hdeg : q.natDegree ≤ 2 := marcinkiewiczGaussian_polynomial_degree_le_two q h0
    (marcinkiewiczGaussian_local_polynomial_realpart_inequality μ q hq)
  have hLp := marcinkiewiczGaussian_memLp_of_even_moments μ
    (marcinkiewiczGaussian_local_polynomial_charFun_even_moments μ q hq) 2
  have hset : integrableExpSet id μ = Set.univ := by
    ext c
    simp only [Set.mem_univ, iff_true]
    exact marcinkiewiczGaussian_local_polynomial_charFun_integrable_exp μ q hq c
  have hcoeff : q.coeff 0 = 0 := by simpa only [Polynomial.eval_zero, Polynomial.coeff_zero_eq_eval_zero] using h0
  have hG : HasGaussianLaw (id : ℝ → ℝ) μ := by
    apply cramerGaussian_complexMGF_quadratic_identification measurable_id.aemeasurable hLp hset
      (A := -Complex.I*((q.coeff 1 : ℝ) : ℂ)) (B := -((q.coeff 2 : ℝ) : ℂ))
    intro z
    rw [marcinkiewiczGaussian_local_polynomial_complexMGF μ q hq]
    unfold marcinkiewiczGaussianPolynomialMGF marcinkiewiczGaussianPolynomialExponential
    congr 1
    rw [Polynomial.aeval_eq_sum_range' (show q.natDegree < 3 by omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      hcoeff, zero_smul, zero_add, Algebra.smul_def]
    ring_nf
    simp
    ring
  simpa only [Measure.map_id] using hG.isGaussian_map

end ProSto.Gaussian
