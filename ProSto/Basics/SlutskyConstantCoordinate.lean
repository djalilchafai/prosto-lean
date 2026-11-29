import Mathlib

/-!
# The constant-coordinate term in Slutsky's proof

Source: `ch-rappels.tex`, proof of Slutsky's lemma, lines 610–613. We use the
course's definition of convergence in law against bounded continuous real test
functions. Applying it to cosine and sine gives convergence of the complex
characteristic-function integrals. The final theorem then factors out the
constant second coordinate exactly as in the displayed proof.

This module proves only this constant-coordinate limit. The preceding
near/far estimate and the final assembly of the two limits into Slutsky's
theorem are separate.
-/

open MeasureTheory Filter Topology

namespace ProSto.Basics

/-- Convergence against bounded continuous real tests gives convergence of
the characteristic-function integrals. The hypothesis is the course's
definition of convergence in law, stated explicitly for the random variables
on this probability space. -/
theorem characteristic_integral_tendsto_of_convergenceInLaw
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    (hLaw : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun n => ∫ ω, f (Xn n ω) ∂μ) atTop
        (𝓝 (∫ ω, f (X ω) ∂μ)))
    (t : ℝ) :
    Tendsto (fun n => ∫ ω, Complex.exp ((t * Xn n ω : ℝ) * Complex.I) ∂μ)
      atTop (𝓝 (∫ ω, Complex.exp ((t * X ω : ℝ) * Complex.I) ∂μ)) := by
  let cosTest : ℝ → ℝ := fun x => Real.cos (t * x)
  let sinTest : ℝ → ℝ := fun x => Real.sin (t * x)
  have hcosContinuous : Continuous cosTest :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsinContinuous : Continuous sinTest :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcosBound : ∃ B : ℝ, ∀ x, |cosTest x| ≤ B :=
    ⟨1, fun x => by simpa [cosTest] using Real.abs_cos_le_one (t * x)⟩
  have hsinBound : ∃ B : ℝ, ∀ x, |sinTest x| ≤ B :=
    ⟨1, fun x => by simpa [sinTest] using Real.abs_sin_le_one (t * x)⟩
  have hcos := hLaw cosTest hcosContinuous hcosBound
  have hsin := hLaw sinTest hsinContinuous hsinBound
  have hcosInt (n : ℕ) : Integrable (fun ω => cosTest (Xn n ω)) μ :=
    Integrable.of_bound ((hcosContinuous.measurable.comp (hXn n)).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun ω => by
        simpa [cosTest, Real.norm_eq_abs] using Real.abs_cos_le_one (t * Xn n ω))
  have hsinInt (n : ℕ) : Integrable (fun ω => sinTest (Xn n ω)) μ :=
    Integrable.of_bound ((hsinContinuous.measurable.comp (hXn n)).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun ω => by
        simpa [sinTest, Real.norm_eq_abs] using Real.abs_sin_le_one (t * Xn n ω))
  have hcosIntX : Integrable (fun ω => cosTest (X ω)) μ :=
    Integrable.of_bound ((hcosContinuous.measurable.comp hX).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun ω => by
        simpa [cosTest, Real.norm_eq_abs] using Real.abs_cos_le_one (t * X ω))
  have hsinIntX : Integrable (fun ω => sinTest (X ω)) μ :=
    Integrable.of_bound ((hsinContinuous.measurable.comp hX).aestronglyMeasurable)
      1 (Filter.Eventually.of_forall fun ω => by
        simpa [sinTest, Real.norm_eq_abs] using Real.abs_sin_le_one (t * X ω))
  have hIntegralFormula (Y : Ω → ℝ)
      (hC : Integrable (fun ω => Real.cos (t * Y ω)) μ)
      (hS : Integrable (fun ω => Real.sin (t * Y ω)) μ) :
      ∫ ω, Complex.exp ((t * Y ω : ℝ) * Complex.I) ∂μ =
        (↑(∫ ω, Real.cos (t * Y ω) ∂μ) : ℂ) +
          (↑(∫ ω, Real.sin (t * Y ω) ∂μ) : ℂ) * Complex.I := by
    have hE : ∀ ω, Complex.exp ((t * Y ω : ℝ) * Complex.I) =
        (Real.cos (t * Y ω) : ℂ) + (Real.sin (t * Y ω) : ℂ) * Complex.I := by
      intro ω
      exact Complex.exp_ofReal_mul_I _
    have hSumInt : Integrable
        (fun ω => (Real.cos (t * Y ω) : ℂ) + (Real.sin (t * Y ω) : ℂ) * Complex.I) μ := by
      exact hC.ofReal.add (hS.ofReal.mul_const Complex.I)
    calc
      ∫ ω, Complex.exp ((t * Y ω : ℝ) * Complex.I) ∂μ =
          ∫ ω, ((Real.cos (t * Y ω) : ℂ) +
            (Real.sin (t * Y ω) : ℂ) * Complex.I) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall hE)
      _ = ∫ ω, (Real.cos (t * Y ω) : ℂ) ∂μ +
            ∫ ω, (Real.sin (t * Y ω) : ℂ) * Complex.I ∂μ :=
          integral_add hC.ofReal (hS.ofReal.mul_const Complex.I)
      _ = (↑(∫ ω, Real.cos (t * Y ω) ∂μ) : ℂ) +
            (↑(∫ ω, Real.sin (t * Y ω) ∂μ) : ℂ) * Complex.I := by
          rw [integral_complex_ofReal, integral_mul_const, integral_complex_ofReal]
  have hReConv : Tendsto
      (fun n => (↑(∫ ω, Real.cos (t * Xn n ω) ∂μ) : ℂ)) atTop
      (𝓝 (↑(∫ ω, Real.cos (t * X ω) ∂μ) : ℂ)) := by
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp hcos
  have hImConv : Tendsto
      (fun n => (↑(∫ ω, Real.sin (t * Xn n ω) ∂μ) : ℂ) * Complex.I) atTop
      (𝓝 ((↑(∫ ω, Real.sin (t * X ω) ∂μ) : ℂ) * Complex.I)) := by
    exact (Complex.continuous_ofReal.mul_const Complex.I).continuousAt.tendsto.comp hsin
  have hSumConv := hReConv.add hImConv
  have hResult : Tendsto
      (fun n => (↑(∫ ω, Real.cos (t * Xn n ω) ∂μ) : ℂ) +
        (↑(∫ ω, Real.sin (t * Xn n ω) ∂μ) : ℂ) * Complex.I) atTop
      (𝓝 ((↑(∫ ω, Real.cos (t * X ω) ∂μ) : ℂ) +
        (↑(∫ ω, Real.sin (t * X ω) ∂μ) : ℂ) * Complex.I)) := by
    exact hSumConv
  have hPointwise (n : ℕ) := hIntegralFormula (Xn n)
    (by simpa [cosTest] using hcosInt n) (by simpa [sinTest] using hsinInt n)
  have hPointwiseX := hIntegralFormula X
    (by simpa [cosTest] using hcosIntX) (by simpa [sinTest] using hsinIntX)
  simpa only [hPointwise, hPointwiseX] using hResult

/-- When the second coordinate is the constant `y`, factor its characteristic
phase out of the expectation and apply the preceding convergence-in-law
result, exactly as in lines 610–613 of the course. -/
theorem constant_coordinate_characteristic_integral_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    (hLaw : ∀ f : ℝ → ℝ, Continuous f → (∃ B : ℝ, ∀ x, |f x| ≤ B) →
      Tendsto (fun n => ∫ ω, f (Xn n ω) ∂μ) atTop
        (𝓝 (∫ ω, f (X ω) ∂μ)))
    (t s y : ℝ) :
    Tendsto
      (fun n => ∫ ω, Complex.exp ((t * Xn n ω + s * y : ℝ) * Complex.I) ∂μ)
      atTop
      (𝓝 (∫ ω, Complex.exp ((t * X ω + s * y : ℝ) * Complex.I) ∂μ)) := by
  have hChar := characteristic_integral_tendsto_of_convergenceInLaw
    μ Xn X hXn hX hLaw t
  let phase : ℂ := Complex.exp ((s * y : ℝ) * Complex.I)
  have hFactor (Z : Ω → ℝ) (ω : Ω) :
      Complex.exp ((t * Z ω + s * y : ℝ) * Complex.I) =
        phase * Complex.exp ((t * Z ω : ℝ) * Complex.I) := by
    dsimp [phase]
    rw [show ((t * Z ω + s * y : ℝ) * Complex.I) =
        (s * y : ℝ) * Complex.I + (t * Z ω : ℝ) * Complex.I by
          push_cast
          noncomm_ring,
      Complex.exp_add]
  have hIntegralFactor (Z : Ω → ℝ) :
      ∫ ω, Complex.exp ((t * Z ω + s * y : ℝ) * Complex.I) ∂μ =
        phase * ∫ ω, Complex.exp ((t * Z ω : ℝ) * Complex.I) ∂μ := by
    calc
      ∫ ω, Complex.exp ((t * Z ω + s * y : ℝ) * Complex.I) ∂μ =
          ∫ ω, phase * Complex.exp ((t * Z ω : ℝ) * Complex.I) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall (hFactor Z))
      _ = phase * ∫ ω, Complex.exp ((t * Z ω : ℝ) * Complex.I) ∂μ :=
        integral_const_mul phase _
  have hScaled : Tendsto
      (fun n => phase * ∫ ω, Complex.exp ((t * Xn n ω : ℝ) * Complex.I) ∂μ)
      atTop
      (𝓝 (phase * ∫ ω, Complex.exp ((t * X ω : ℝ) * Complex.I) ∂μ)) :=
    tendsto_const_nhds.mul hChar
  have hFactorN (n : ℕ) := hIntegralFactor (Xn n)
  have hFactorX := hIntegralFactor X
  simpa only [hFactorN, hFactorX] using hScaled

end ProSto.Basics
