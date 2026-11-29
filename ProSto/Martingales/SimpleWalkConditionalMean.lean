import ProSto.Martingales.SimpleWalkTwoPointInterpolation
import Mathlib.Probability.ConditionalExpectation

/-!
# Conditional mean of the last symmetric walk increment

Source: `ch-martingales.tex`, proof of `martrepr`, lines 404–437. This module
formalizes the conditional-expectation step after the two-point interpolation:
an increment independent of the past and with mean zero has conditional mean
zero; consequently, the conditional expectation of the interpolated value is
the average of its two values at `-1` and `1`. Integrability assumptions for
the terms to which Mathlib's pull-out theorem is applied are explicit. The
source's construction of the measurable functions of the past is not proved
here.
-/

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory

namespace ProSto.Martingales

/-- A variable measurable with respect to its own generated sigma-algebra,
independent of the past, has conditional expectation equal to its mean. The
zero-mean specialization is the step used for the symmetric walk increment. -/
theorem simple_walk_independent_increment_condExp_eq_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure[mΩ] Ω)
    (ℱ : MeasurableSpace Ω) (hℱ : ℱ ≤ mΩ)
    [SigmaFinite (μ.trim hℱ)] (Z : Ω → ℝ)
    (hZAmbient : Measurable[mΩ] Z)
    (hPastIndep : Indep (MeasurableSpace.comap Z (borel ℝ)) ℱ μ)
    (hZmean : ∫ ω, Z ω ∂μ = 0) :
    μ[Z | ℱ] =ᵐ[μ] fun _ => (0 : ℝ) := by
  have hZsub : MeasurableSpace.comap Z (borel ℝ) ≤ mΩ :=
    hZAmbient.comap_le
  have hZmeas : StronglyMeasurable[MeasurableSpace.comap Z (borel ℝ)] Z :=
    (comap_measurable Z).stronglyMeasurable
  have h := condExp_indep_eq hZsub hℱ hZmeas hPastIndep
  simpa [hZmean] using h

/-- The predictable average and coefficient are strongly measurable whenever
the two endpoint values are strongly measurable with respect to the past. -/
theorem simple_walk_average_and_coefficient_stronglyMeasurable
    {Ω : Type*} [MeasurableSpace Ω] (ℱ : MeasurableSpace Ω)
    (Fplus Fminus : Ω → ℝ)
    (hPlus : StronglyMeasurable[ℱ] Fplus)
    (hMinus : StronglyMeasurable[ℱ] Fminus) :
    StronglyMeasurable[ℱ] (fun ω => (Fplus ω + Fminus ω) / 2) ∧
    StronglyMeasurable[ℱ] (fun ω => (Fplus ω - Fminus ω) / 2) := by
  constructor
  · simpa [div_eq_mul_inv] using (hPlus.add hMinus).mul_const (1 / 2 : ℝ)
  · simpa [div_eq_mul_inv] using (hPlus.sub hMinus).mul_const (1 / 2 : ℝ)

/-- Under the two-point identity from the source proof, the process value is
the predictable average plus the predictable coefficient times the last
increment. This is the representation to which the conditional-expectation
calculation is applied. -/
theorem simple_walk_interpolation_as_average_plus_increment
    {Ω : Type*} (M Fplus Fminus Z : Ω → ℝ)
    (hSign : ∀ ω, Z ω = -1 ∨ Z ω = 1)
    (hInterpolation : ∀ ω,
      M ω = Fminus ω * ((1 - Z ω) / 2) +
        Fplus ω * ((1 + Z ω) / 2)) :
    M = (fun ω => (Fplus ω + Fminus ω) / 2) +
      (fun ω => ((Fplus ω - Fminus ω) / 2) * Z ω) := by
  funext ω
  rw [hInterpolation ω]
  let f : ℝ → ℝ := fun z =>
    Fminus ω * ((1 - z) / 2) + Fplus ω * ((1 + z) / 2)
  have hAffine := simple_walk_two_point_affine_decomposition f (Z ω) (hSign ω)
  change f (Z ω) = _
  rw [hAffine]
  simp [f]

/-- If the last increment is independent of the past and centered, the
conditional expectation of the source's two-point interpolation is the
average of its endpoint values. This is the central probabilistic step in the
proof of `martrepr`; integrability of the predictable terms is explicit. -/
theorem simple_walk_condExp_interpolation_eq_average
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure[mΩ] Ω)
    (ℱ : MeasurableSpace Ω) (hℱ : ℱ ≤ mΩ)
    [SigmaFinite (μ.trim hℱ)] (M Fplus Fminus Z : Ω → ℝ)
    (hSign : ∀ ω, Z ω = -1 ∨ Z ω = 1)
    (hInterpolation : ∀ ω,
      M ω = Fminus ω * ((1 - Z ω) / 2) +
        Fplus ω * ((1 + Z ω) / 2))
    (hPlusMeas : StronglyMeasurable[ℱ] Fplus)
    (hMinusMeas : StronglyMeasurable[ℱ] Fminus)
    (hAverageIntegrable : Integrable
      (fun ω => (Fplus ω + Fminus ω) / 2) μ)
    (hCoefficientIncrementIntegrable : Integrable
      (fun ω => ((Fplus ω - Fminus ω) / 2) * Z ω) μ)
    (hIncrementIntegrable : Integrable Z μ)
    (hIncrementMean : ∫ ω, Z ω ∂μ = 0)
    (hIncrementMeas : Measurable[mΩ] Z)
    (hPastIndep : Indep (MeasurableSpace.comap Z (borel ℝ)) ℱ μ) :
    μ[M | ℱ] =ᵐ[μ] fun ω => (Fplus ω + Fminus ω) / 2 := by
  obtain ⟨hAverageMeas, hCoefficientMeas⟩ :=
    simple_walk_average_and_coefficient_stronglyMeasurable
      ℱ Fplus Fminus hPlusMeas hMinusMeas
  have hIncrementCondExp := simple_walk_independent_increment_condExp_eq_zero
    (mΩ := mΩ) (μ := μ) (ℱ := ℱ) (hℱ := hℱ) (Z := Z)
    hIncrementMeas hPastIndep hIncrementMean
  have hPullOut := condExp_mul_of_stronglyMeasurable_left
    hCoefficientMeas hCoefficientIncrementIntegrable hIncrementIntegrable
  have hIncrementTerm :
      μ[(fun ω => ((Fplus ω - Fminus ω) / 2) * Z ω) | ℱ] =ᵐ[μ]
        fun _ => (0 : ℝ) := by
    filter_upwards [hPullOut, hIncrementCondExp] with ω hPull hZ
    calc
      μ[(fun ω => ((Fplus ω - Fminus ω) / 2) * Z ω) | ℱ] ω =
          ((Fplus ω - Fminus ω) / 2) * μ[Z | ℱ] ω := by
            have hFun :
                (fun ω => ((Fplus ω - Fminus ω) / 2) * Z ω) =
                  (fun ω => (Fplus ω - Fminus ω) / 2) * Z := rfl
            rw [hFun]
            simpa only [Pi.mul_apply] using hPull
      _ = 0 := by rw [hZ]; ring
  have hAverageCondExp := condExp_of_stronglyMeasurable hℱ
    hAverageMeas hAverageIntegrable
  have hAdd := condExp_add hAverageIntegrable
    hCoefficientIncrementIntegrable ℱ
  have hDecomposition := simple_walk_interpolation_as_average_plus_increment
    M Fplus Fminus Z hSign hInterpolation
  rw [hDecomposition]
  filter_upwards [hAdd, hIncrementTerm] with ω hAdd hIncrement
  have hAverage := congrFun hAverageCondExp ω
  have hAddPoint := by simpa only [Pi.add_apply] using hAdd
  rw [hAddPoint, hAverage, hIncrement]
  ring

end ProSto.Martingales
