import ProSto.Gaussian.MaxwellSmoothingCovariance
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The characteristic-function quotient in Maxwell's smoothing argument

Source: `ch-gaussiennes.tex:435–440`. Given the source covariance identity
`Kε=K+ε²I`, the Gaussian characteristic formulas for `Xε` and `Z`, and the
independent-sum factorization, divide by the nonzero noise characteristic
function to identify the characteristic function of `X`. No limit in ε is
used. The smoothing Gaussian formulas and covariance-form identity are
explicit interfaces; they are not derived here from the density argument.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- Division by the standard Gaussian factor gives the characteristic
function with covariance form `K`, and hence identifies the law of `X` as
centered Gaussian when `K` is positive semidefinite. -/
theorem maxwell_smoothing_characteristic_quotient_identifies_gaussian
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (X Z Xε : Ω → E)
    (hX : AEMeasurable X μ) (hZ : AEMeasurable Z μ)
    (hIndependent : X ⟂ᵢ[μ] Z)
    (ε : ℝ) (hSmooth : Xε =ᵐ[μ] fun ω => X ω + ε • Z ω)
    (K Kε : E →L[ℝ] E →L[ℝ] ℝ)
    (hCovariance : ∀ t, Kε t t = K t t + ε ^ 2 * ‖t‖ ^ 2)
    (hSmoothedChar : ∀ t,
      charFun (μ.map Xε) t = Complex.exp (-Kε t t / 2))
    (hNoiseChar : ∀ t,
      charFun (μ.map Z) (ε • t) = Complex.exp (-ε ^ 2 * ‖t‖ ^ 2 / 2))
    (hK : K.toBilinForm.IsPosSemidef) :
    (∀ t, charFun (μ.map X) t = Complex.exp (-K t t / 2)) ∧
      IsGaussian (μ.map X) := by
  have hChar : ∀ t, charFun (μ.map X) t = Complex.exp (-K t t / 2) := by
    intro t
    have hFactor := maxwell_smoothing_charFun_factorization_of_identity
      X Z Xε hX hZ hIndependent ε hSmooth t
    have hNoiseNe : Complex.exp (-ε ^ 2 * ‖t‖ ^ 2 / 2) ≠ 0 :=
      Complex.exp_ne_zero _
    calc
      charFun (μ.map X) t =
          charFun (μ.map X) t * charFun (μ.map Z) (ε • t) /
            charFun (μ.map Z) (ε • t) := by
              rw [mul_div_cancel_right₀ _ (by rw [hNoiseChar]; exact hNoiseNe)]
      _ = charFun (μ.map Xε) t / charFun (μ.map Z) (ε • t) := by
            rw [hFactor]
      _ = Complex.exp (-Kε t t / 2) /
            Complex.exp (-ε ^ 2 * ‖t‖ ^ 2 / 2) := by
            rw [hSmoothedChar t, hNoiseChar t]
      _ = Complex.exp (-K t t / 2) := by
            rw [← Complex.exp_sub, hCovariance t]
            congr 1
            push_cast
            ring_nf
  have hGaussianForm : ∀ t,
      charFun (μ.map X) t =
        Complex.exp (inner ℝ t (0 : E) * Complex.I - K t t / 2) := by
    intro t
    rw [hChar t]
    congr 1
    simp [inner_zero_right]
    ring_nf
  exact ⟨hChar, (isGaussian_iff_gaussian_charFun).2
    ⟨0, K, hK, hGaussianForm⟩⟩

/-- The covariance form of any finite-variance law is positive semidefinite,
so it supplies the positivity premise in the preceding quotient theorem. -/
theorem maxwell_smoothing_identifies_law_with_covariance
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (X Z Xε : Ω → E)
    (hX : AEMeasurable X μ) (hZ : AEMeasurable Z μ)
    (hIndependent : X ⟂ᵢ[μ] Z)
    (ε : ℝ) (hSmooth : Xε =ᵐ[μ] fun ω => X ω + ε • Z ω)
    (Kε : E →L[ℝ] E →L[ℝ] ℝ)
    (hCovariance : ∀ t,
      Kε t t = covarianceBilin (μ.map X) t t + ε ^ 2 * ‖t‖ ^ 2)
    (hSmoothedChar : ∀ t,
      charFun (μ.map Xε) t = Complex.exp (-Kε t t / 2))
    (hNoiseChar : ∀ t,
      charFun (μ.map Z) (ε • t) = Complex.exp (-ε ^ 2 * ‖t‖ ^ 2 / 2)) :
    (∀ t, charFun (μ.map X) t =
      Complex.exp (-covarianceBilin (μ.map X) t t / 2)) ∧
      IsGaussian (μ.map X) := by
  exact maxwell_smoothing_characteristic_quotient_identifies_gaussian
    X Z Xε hX hZ hIndependent ε hSmooth (covarianceBilin (μ.map X)) Kε
    hCovariance hSmoothedChar hNoiseChar
    (isPosSemidef_covarianceBilin (μ := μ.map X))

end ProSto.Gaussian
