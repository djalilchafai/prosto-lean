import ProSto.Gaussian.MarcinkiewiczGaussianOriginalExponentialMoments
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The entire complex MGF and its polynomial exponential formula are
derived from primitive local polynomial characteristic data. Positivity of
the original probability integral gives the resulting polynomial inequality.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

noncomputable section
namespace ProSto.Gaussian

def marcinkiewiczGaussianPolynomialMGF (q : Polynomial ℝ) (z : ℂ) : ℂ :=
  marcinkiewiczGaussianPolynomialExponential q (-Complex.I*z)

theorem marcinkiewiczGaussian_local_polynomial_complexMGF
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : Polynomial ℝ)
    (hq : ∀ᶠ t : ℝ in 𝓝 0, charFun μ t = Complex.exp ((q.eval t : ℝ) : ℂ)) :
    complexMGF id μ = marcinkiewiczGaussianPolynomialMGF q := by
  have hset : integrableExpSet id μ = Set.univ := by
    ext t
    simp only [Set.mem_univ, iff_true]
    exact marcinkiewiczGaussian_local_polynomial_charFun_integrable_exp μ q hq t
  have hM : AnalyticOnNhd ℂ (complexMGF id μ) univ :=
    fun z _ ↦ analyticAt_complexMGF (by simp [hset])
  have hG : Differentiable ℂ (marcinkiewiczGaussianPolynomialMGF q) :=
    (marcinkiewiczGaussianPolynomialExponential_entire q).comp
      (differentiable_id.const_mul (-Complex.I))
  have hGa : AnalyticOnNhd ℂ (marcinkiewiczGaussianPolynomialMGF q) univ :=
    hG.differentiableOn.analyticOnNhd isOpen_univ
  let t : ℕ → ℝ := fun n ↦ 1/((n : ℝ)+1)
  have ht : Tendsto t atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hz : Tendsto (fun n ↦ (t n : ℂ)*Complex.I) atTop (𝓝 (0 : ℂ)) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul_const Complex.I
  have hz' : Tendsto (fun n ↦ (t n : ℂ)*Complex.I) atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hz, ?_⟩
    filter_upwards [] with n
    simp only [mem_compl_iff, mem_singleton_iff]
    apply mul_ne_zero _ Complex.I_ne_zero
    apply Complex.ofReal_ne_zero.mpr
    dsimp [t]
    positivity
  have hE : ∀ᶠ n : ℕ in atTop,
      complexMGF id μ ((t n : ℂ)*Complex.I) =
        marcinkiewiczGaussianPolynomialMGF q ((t n : ℂ)*Complex.I) := by
    filter_upwards [ht.eventually hq] with n hn
    rw [complexMGF_id_mul_I, hn]
    have he : -Complex.I*((t n : ℂ)*Complex.I) = (t n : ℂ) := by
      ring_nf
      simp
    simp only [marcinkiewiczGaussianPolynomialMGF, he,
      marcinkiewiczGaussianPolynomialExponential_real]
  exact hM.eq_of_frequently_eq hGa (hz'.frequently hE.frequently)

theorem marcinkiewiczGaussian_local_polynomial_realpart_inequality
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : Polynomial ℝ)
    (hq : ∀ᶠ t : ℝ in 𝓝 0, charFun μ t = Complex.exp ((q.eval t : ℝ) : ℂ)) (z : ℂ) :
    (q.aeval z).re ≤ (q.aeval (Complex.I*z.im)).re := by
  have hform := marcinkiewiczGaussian_local_polynomial_complexMGF μ q hq
  have hchar : complexMGF id μ (Complex.I*z) = marcinkiewiczGaussianPolynomialExponential q z := by
    rw [hform]
    have he : -Complex.I*(Complex.I*z) = z := by ring_nf; simp
    simp only [marcinkiewiczGaussianPolynomialMGF, he]
  have hreal : complexMGF id μ ((-z.im : ℝ) : ℂ) =
      marcinkiewiczGaussianPolynomialExponential q (Complex.I*z.im) := by
    rw [hform]
    unfold marcinkiewiczGaussianPolynomialMGF
    congr 1
    push_cast
    ring
  apply Real.exp_le_exp.mp
  calc
    Real.exp (q.aeval z).re = ‖marcinkiewiczGaussianPolynomialExponential q z‖ :=
      (Complex.norm_exp _).symm
    _ = ‖complexMGF id μ (Complex.I*z)‖ := congrArg norm hchar.symm
    _ ≤ mgf id μ (-z.im) := by simpa using (norm_complexMGF_le_mgf (X := id) (μ := μ) (z := Complex.I*z))
    _ = ‖complexMGF id μ ((-z.im : ℝ) : ℂ)‖ := by
      rw [complexMGF_ofReal]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg mgf_nonneg]
    _ = Real.exp (q.aeval (Complex.I*z.im)).re := by
      rw [hreal]
      exact Complex.norm_exp _

end ProSto.Gaussian
