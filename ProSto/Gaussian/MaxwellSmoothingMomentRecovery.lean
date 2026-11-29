import ProSto.Gaussian.MaxwellSmoothingCharacteristicFactorization
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Recovering the first two moments from Maxwell's Gaussian smoothing

Source: `ch-gaussiennes.tex:435–440`. The regularization proof uses
`Xε = X + ε Z`, with independent `X` and standard Gaussian `Z`; it first
deduces that `X` is centered and square integrable, then compares covariances
and divides characteristic functions. This module establishes the moment
recovery from the displayed identity under explicit L²/centering interfaces.
The smooth, rotation-invariant, product, and Gaussian properties of the
regularized law remain inputs to the next step, not conclusions here.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- If `Xε = X + ε Z`, and both the smoothed variable and `Z` are in L²,
then `X` is in L². This is the first moment-transfer step in the source's
regularization argument. -/
theorem maxwell_smoothing_recovers_memLp_two
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Z Xε : Ω → E) (ε : ℝ)
    (hX : AEStronglyMeasurable X μ)
    (hXεL2 : MemLp Xε 2 μ) (hZL2 : MemLp Z 2 μ)
    (hSmooth : ∀ ω, Xε ω = X ω + ε • Z ω) :
    MemLp X 2 μ := by
  have hResidual : MemLp (fun ω => Xε ω - ε • Z ω) 2 μ :=
    hXεL2.sub (hZL2.const_smul ε)
  apply hResidual.congr_norm hX
  filter_upwards with ω
  rw [hSmooth ω]
  simp

/-- Centering passes from `Xε` and the standard-noise term to `X` in the
source identity `Xε = X + ε Z`. The integrability needed for the Bochner
integrals follows from the stated L² assumptions. -/
theorem maxwell_smoothing_recovers_centering
    {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (X Z Xε : Ω → E) (ε : ℝ)
    (hX : AEStronglyMeasurable X μ)
    (hXεL2 : MemLp Xε 2 μ) (hZL2 : MemLp Z 2 μ)
    (hXεCenter : ∫ ω, Xε ω ∂μ = 0)
    (hZCenter : ∫ ω, Z ω ∂μ = 0)
    (hSmooth : ∀ ω, Xε ω = X ω + ε • Z ω) :
    ∫ ω, X ω ∂μ = 0 := by
  have hXL2 : MemLp X 2 μ :=
    maxwell_smoothing_recovers_memLp_two X Z Xε ε
      hX hXεL2 hZL2 hSmooth
  have hXInt := hXL2.integrable (by norm_num)
  have hXεInt := hXεL2.integrable (by norm_num)
  have hZInt := hZL2.integrable (by norm_num)
  have hEZInt : Integrable (fun ω => ε • Z ω) μ :=
    (hZL2.const_smul ε).integrable (by norm_num)
  have hIntegral :
      ∫ ω, Xε ω ∂μ = (∫ ω, X ω ∂μ) + ε • ∫ ω, Z ω ∂μ := by
    calc
      ∫ ω, Xε ω ∂μ = ∫ ω, (X ω + ε • Z ω) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all μ hSmooth
      _ = (∫ ω, X ω ∂μ) + ε • ∫ ω, Z ω ∂μ := by
        rw [integral_add hXInt hEZInt]
        rw [integral_smul]
  rw [hXεCenter, hZCenter] at hIntegral
  simpa using hIntegral.symm

/-- The characteristic-function factorization needed for Maxwell's quotient
argument. Independence and the smoothing identity are visible assumptions;
the regularized Gaussian law is not silently inferred here. -/
theorem maxwell_smoothing_charFun_factorization_of_identity
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (X Z Xε : Ω → E)
    (hX : AEMeasurable X μ) (hZ : AEMeasurable Z μ)
    (hIndependent : X ⟂ᵢ[μ] Z)
    (ε : ℝ) (hSmooth : ∀ᵐ ω ∂μ, Xε ω = X ω + ε • Z ω) (t : E) :
    charFun (μ.map Xε) t =
      charFun (μ.map X) t * charFun (μ.map Z) (ε • t) := by
  have hMap : μ.map Xε = μ.map (fun ω => X ω + ε • Z ω) := by
    apply Measure.map_congr hSmooth
  rw [hMap]
  exact maxwell_smoothing_charFun_factorization X Z hX hZ hIndependent ε t

end ProSto.Gaussian
