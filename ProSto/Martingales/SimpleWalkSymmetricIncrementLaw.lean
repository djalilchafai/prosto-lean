import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The actual symmetric two-point increment law supplies support and centering

Source: `ch-martingales.tex:martrepr`, iid law (δ₁+δ₋₁)/2.
-/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

def simpleWalkSymmetricIncrementLaw : Measure ℝ :=
  ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (1 : ℝ) +
    ((2 : ℝ≥0∞)⁻¹) • Measure.dirac (-1 : ℝ)

theorem simpleWalkSymmetricIncrementLaw_support :
    ∀ᵐ x ∂simpleWalkSymmetricIncrementLaw, x = -1 ∨ x = 1 := by
  simp [simpleWalkSymmetricIncrementLaw]

theorem simpleWalkSymmetricIncrementLaw_mean :
    (∫ x, x ∂simpleWalkSymmetricIncrementLaw) = 0 := by
  rw [simpleWalkSymmetricIncrementLaw, integral_add_measure]
  · simp
  · exact (integrable_dirac (by simp)).smul_measure (by norm_num)
  · exact (integrable_dirac (by simp)).smul_measure (by norm_num)

theorem simpleWalk_increment_law_properties
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (Z : Ω → ℝ)
    (h : HasLaw Z simpleWalkSymmetricIncrementLaw μ) :
    (∀ᵐ ω ∂μ, Z ω = -1 ∨ Z ω = 1) ∧ (∫ ω, Z ω ∂μ) = 0 := by
  constructor
  · exact (h.ae_iff (by fun_prop)).mpr simpleWalkSymmetricIncrementLaw_support
  · rw [h.integral_eq, simpleWalkSymmetricIncrementLaw_mean]

end ProSto.Martingales
