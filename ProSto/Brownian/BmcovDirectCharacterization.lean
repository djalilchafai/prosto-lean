import ProSto.Brownian.CovarianceIndependentIncrement
import Mathlib.Probability.BrownianMotion.Basic

/-!
# Direct implication in `bmcov`

Source: `ch-brownien.tex`, Theorem `bmcov`, forward implication,
lines 288–296. The Brownian finite-dimensional laws give Gaussian marginals,
their centered Gaussian laws give the required means and second moments, and
the independent-increments property makes the future increment orthogonal to
the present value in the expectation calculation. The calculation for `s ≤ t`
uses `CovarianceIndependentIncrement`; covariance symmetry handles the other
time order.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- The forward implication of `bmcov`: a Brownian process is Gaussian,
centered, and has second moment kernel `min(s,t)`. The covariance calculation
for `s ≤ t` follows the displayed decomposition in the course.
-/
theorem gaussian_centered_min_second_moment_of_isBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    IsGaussianProcess B P ∧
    (∀ t, ∫ ω, B t ω ∂P = 0) ∧
    (∀ s t, ∫ ω, B s ω * B t ω ∂P = min (s : ℝ) (t : ℝ)) := by
  let hPre := hB.toIsPreBrownianReal
  letI : IsProbabilityMeasure P := hPre.isGaussianProcess.isProbabilityMeasure
  have hGaussian : IsGaussianProcess B P := hPre.isGaussianProcess
  have hCentered (t : ℝ≥0) : ∫ ω, B t ω ∂P = 0 := hPre.integral_eval t
  have hSecondMoment (s t : ℝ≥0) (hst : s ≤ t) :
      ∫ ω, B s ω * B t ω ∂P = (s : ℝ) := by
    let U : Ω → ℝ := fun ω => B s ω
    let V : Ω → ℝ := fun ω => B t ω - B s ω
    have hIndep : U ⟂ᵢ[P] V := by
      exact hPre.hasIndepIncrements.indepFun_eval_sub
        (r := 0) (s := s) (t := t) (show 0 ≤ s by positivity) hst
        hPre.eval_zero_ae_eq_zero
    have hUmem : MemLp U 2 P := by
      simpa [U] using (hPre.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    have hVmem : MemLp V 2 P := by
      change MemLp (B t - B s) 2 P
      exact (hPre.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.sub
        (hPre.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
    have hU : Integrable U P := hUmem.integrable (by norm_num)
    have hV : Integrable V P := hVmem.integrable (by norm_num)
    have hUV : Integrable (fun ω => U ω * V ω) P := hUmem.integrable_mul hVmem
    have hUsq : Integrable (fun ω => U ω * U ω) P := hUmem.integrable_mul hUmem
    have hVCentered : ∫ ω, V ω ∂P = 0 := by
      rw [show V = fun ω => B t ω - B s ω by rfl]
      rw [integral_sub (hPre.integrable_eval t) (hPre.integrable_eval s)]
      rw [hCentered t, hCentered s]
      simp
    have hUmean : ∫ ω, U ω ∂P = 0 := by
      simpa [U] using hCentered s
    have hUvariance : Var[U; P] = (s : ℝ) := by
      simpa [U] using (hPre.hasLaw_eval s).variance_eq
    have hUsqValue : ∫ ω, U ω * U ω ∂P = s := by
      rw [variance_eq_sub hUmem] at hUvariance
      simp only [hUmean] at hUvariance
      simpa [pow_two] using hUvariance
    have hCalc := covariance_from_independent_centered_increment P
      U V (s : ℝ) hIndep hU hV hUV hUsq hVCentered hUsqValue
    have hdecomp (ω : Ω) : U ω + V ω = B t ω := by
      simp [U, V]
    have hProduct : (fun ω => U ω * (U ω + V ω)) =
        fun ω => B s ω * B t ω := by
      funext ω
      rw [hdecomp]
    rw [hProduct] at hCalc
    exact hCalc
  have hMoment (s t : ℝ≥0) :
      ∫ ω, B s ω * B t ω ∂P = min (s : ℝ) (t : ℝ) := by
    by_cases hst : s ≤ t
    · rw [hSecondMoment s t hst]
      exact (min_eq_left (show (s : ℝ) ≤ (t : ℝ) by exact_mod_cast hst)).symm
    · have hts : t ≤ s := le_of_not_ge hst
      calc
        (∫ ω, B s ω * B t ω ∂P) = ∫ ω, B t ω * B s ω ∂P := by
          congr 1
          funext ω
          ring
        _ = (t : ℝ) := hSecondMoment t s hts
        _ = min (s : ℝ) (t : ℝ) := by
          rw [min_eq_right (show (t : ℝ) ≤ (s : ℝ) by exact_mod_cast hts)]
  exact ⟨hGaussian, hCentered, hMoment⟩

end ProSto.Brownian
