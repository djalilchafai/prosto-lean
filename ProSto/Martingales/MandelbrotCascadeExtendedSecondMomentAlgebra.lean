import Mathlib.Probability.Independence.Integration
import Mathlib.Basic.ENNReal.Inv

/-! Extended second moments retain possible infinity. The elementary square
expansion below is used only with nonnegative original random variables. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

def mandelbrotCascadeExtendedSecondMoment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℝ) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal ((Z ω)^2) ∂P

theorem mandelbrotCascadeExtended_square_algebra (x y a b : ℝ)
    (hx : 0≤x) (hy : 0≤y) (ha : 0≤a) (hb : 0≤b) :
    ENNReal.ofReal ((x/2*a+y/2*b)^2) =
      (1/4:ℝ≥0∞)*ENNReal.ofReal (x^2)*ENNReal.ofReal (a^2) +
      (1/4:ℝ≥0∞)*ENNReal.ofReal (y^2)*ENNReal.ofReal (b^2) +
      (1/2:ℝ≥0∞)*ENNReal.ofReal (x*y)*ENNReal.ofReal (a*b) := by
  have he : (x/2*a+y/2*b)^2 = (1/4:ℝ)*(x^2*a^2)+(1/4:ℝ)*(y^2*b^2)+(1/2:ℝ)*((x*y)*(a*b)) := by ring
  rw [he,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/4),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/4),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2),
    ENNReal.ofReal_mul (sq_nonneg x),ENNReal.ofReal_mul (sq_nonneg y),
    ENNReal.ofReal_mul (mul_nonneg hx hy)]
  simp only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4),
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
  norm_num [mul_assoc]

theorem mandelbrotCascadeExtended_square_split
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y A B : Ω → ℝ) (hmX : Measurable X) (hmY : Measurable Y)
    (hmA : Measurable A) (hmB : Measurable B)
    (hX : 0≤ᵐ[P] X) (hY : 0≤ᵐ[P] Y) (hA : 0≤ᵐ[P] A) (hB : 0≤ᵐ[P] B) :
    mandelbrotCascadeExtendedSecondMoment P (fun ω => X ω/2*A ω+Y ω/2*B ω) =
      (1/4:ℝ≥0∞)*(∫⁻ ω,ENNReal.ofReal ((X ω)^2)*ENNReal.ofReal ((A ω)^2) ∂P) +
      (1/4:ℝ≥0∞)*(∫⁻ ω,ENNReal.ofReal ((Y ω)^2)*ENNReal.ofReal ((B ω)^2) ∂P) +
      (1/2:ℝ≥0∞)*(∫⁻ ω,ENNReal.ofReal (X ω*Y ω)*ENNReal.ofReal (A ω*B ω) ∂P) := by
  unfold mandelbrotCascadeExtendedSecondMoment
  have he : (fun ω => ENNReal.ofReal ((X ω/2*A ω+Y ω/2*B ω)^2)) =ᵐ[P]
      (fun ω => (1/4:ℝ≥0∞)*ENNReal.ofReal ((X ω)^2)*ENNReal.ofReal ((A ω)^2)+
        (1/4:ℝ≥0∞)*ENNReal.ofReal ((Y ω)^2)*ENNReal.ofReal ((B ω)^2)+
        (1/2:ℝ≥0∞)*ENNReal.ofReal (X ω*Y ω)*ENNReal.ofReal (A ω*B ω)) := by
    filter_upwards [hX,hY,hA,hB] with ω hx hy ha hb
    exact mandelbrotCascadeExtended_square_algebra _ _ _ _ hx hy ha hb
  rw [lintegral_congr_ae he,lintegral_add_left (by fun_prop),lintegral_add_left (by fun_prop)]
  simp_rw [mul_assoc]
  rw [lintegral_const_mul'' _ (by fun_prop),lintegral_const_mul'' _ (by fun_prop),
    lintegral_const_mul'' _ (by fun_prop)]

end ProSto.Martingales
