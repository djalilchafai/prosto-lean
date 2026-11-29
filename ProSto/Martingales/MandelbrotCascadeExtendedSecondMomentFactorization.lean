import ProSto.Martingales.MandelbrotCascadeExtendedSecondMomentAlgebra
import Mathlib.Probability.IdentDistrib

/-! Independence factorization for actual nonnegative extended integrals;
no finite second moments are required. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

theorem mandelbrotCascadeExtended_identDistrib
    {Ω Ψ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {P : Measure Ω} {Q : Measure Ψ} {X : Ω → ℝ} {Y : Ψ → ℝ}
    (h : IdentDistrib X Y P Q) :
    mandelbrotCascadeExtendedSecondMoment P X=mandelbrotCascadeExtendedSecondMoment Q Y :=
  (h.comp (show Measurable (fun x : ℝ => ENNReal.ofReal (x^2)) by fun_prop)).lintegral_eq

theorem mandelbrotCascadeExtended_clip_product
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) (hmX : Measurable X) (hmY : Measurable Y) (hi : IndepFun X Y P) :
    (∫⁻ ω,ENNReal.ofReal (X ω)*ENNReal.ofReal (Y ω) ∂P) =
      (∫⁻ ω,ENNReal.ofReal (X ω) ∂P)*(∫⁻ ω,ENNReal.ofReal (Y ω) ∂P) :=
  lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (ENNReal.measurable_ofReal.comp hmX).aemeasurable
    (ENNReal.measurable_ofReal.comp hmY).aemeasurable
    (hi.comp ENNReal.measurable_ofReal ENNReal.measurable_ofReal)

theorem mandelbrotCascadeExtended_square_product
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) (hmX : Measurable X) (hmY : Measurable Y) (hi : IndepFun X Y P) :
    (∫⁻ ω,ENNReal.ofReal ((X ω)^2)*ENNReal.ofReal ((Y ω)^2) ∂P) =
      mandelbrotCascadeExtendedSecondMoment P X*mandelbrotCascadeExtendedSecondMoment P Y :=
  mandelbrotCascadeExtended_clip_product P (fun ω => (X ω)^2) (fun ω => (Y ω)^2)
    (hmX.pow_const 2) (hmY.pow_const 2)
    (hi.comp (show Measurable (fun x : ℝ => x^2) by fun_prop)
      (show Measurable (fun x : ℝ => x^2) by fun_prop))

theorem mandelbrotCascadeExtended_nonnegative_product_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) (hX : Integrable X P) (hY : Integrable Y P)
    (hi : IndepFun X Y P) (hposX : 0≤ᵐ[P] X) (hposY : 0≤ᵐ[P] Y) :
    (∫⁻ ω,ENNReal.ofReal (X ω*Y ω) ∂P) =
      ENNReal.ofReal ((∫ ω,X ω ∂P)*(∫ ω,Y ω ∂P)) := by
  have hint : Integrable (fun ω => X ω*Y ω) P := hi.integrable_mul hX hY
  have hpos : 0≤ᵐ[P] (fun ω => X ω*Y ω) := by
    filter_upwards [hposX,hposY] with ω hx hy
    exact mul_nonneg hx hy
  rw [← ofReal_integral_eq_lintegral_ofReal hint hpos,
    hi.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable]

end ProSto.Martingales
