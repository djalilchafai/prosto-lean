import Mathlib.Probability.BrownianMotion.Basic
import ProSto.Brownian.GaussianScaledLaw
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Source `bm` (1624–1647): derive all increment moments from actual Gaussian
laws, with the standard-normal constant. These are analytic lemmas used on
the constructed source juxtaposition, not target Brownian-model assumptions. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

def brownianStandardAbsMoment (p : ℝ) : ℝ := ∫ x : ℝ, ‖x‖^p ∂gaussianReal 0 1

theorem brownianStandardAbsMoment_nonneg (p : ℝ) : 0 ≤ brownianStandardAbsMoment p :=
  integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg x) p)

theorem gaussianReal_norm_rpow_integrable (v : ℝ≥0) (p : ℝ) (hp : 0 < p) :
    Integrable (fun x : ℝ => ‖x‖^p) (gaussianReal 0 v) := by
  have hm : MemLp id (ENNReal.ofReal p) (gaussianReal 0 v) :=
    memLp_id_gaussianReal' _ ENNReal.ofReal_ne_top
  have hh := hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal hp.le, id_eq] using hh

theorem gaussianReal_norm_rpow_moment (v : ℝ≥0) (p : ℝ) (hp : 0 < p) :
    (∫ x : ℝ, ‖x‖^p ∂gaussianReal 0 v) = brownianStandardAbsMoment p*(v : ℝ)^(p/2) := by
  have hs := sqrt_mul_standard_gaussian_hasLaw (gaussianReal 0 1) id HasLaw.id
    (v : ℝ) (NNReal.coe_nonneg v)
  rw [Real.toNNReal_coe] at hs
  have hm : Measurable (fun x : ℝ => ‖x‖^p) :=
    (Real.continuous_rpow_const hp.le).measurable.comp measurable_norm
  calc
    (∫ x : ℝ, ‖x‖^p ∂gaussianReal 0 v) =
        ∫ x : ℝ, ‖Real.sqrt (v : ℝ)*x‖^p ∂gaussianReal 0 1 := (hs.integral_comp hm.aestronglyMeasurable).symm
    _ = ∫ x : ℝ, (Real.sqrt (v : ℝ))^p*‖x‖^p ∂gaussianReal 0 1 := by
      congr 1
      funext x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _), Real.norm_eq_abs]
    _ = (Real.sqrt (v : ℝ))^p*brownianStandardAbsMoment p := integral_const_mul _ _
    _ = brownianStandardAbsMoment p*(v : ℝ)^(p/2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg v)]
      have he : (1/2 : ℝ)*p = p/2 := by ring
      rw [he, mul_comm]

/-- The actual moment identity used at p=4 and then at all even orders. -/
theorem preBrownian_increment_absolute_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) (p : ℝ) (hp : 0 < p) (s t : ℝ≥0) :
    Integrable (fun ω => ‖B s ω-B t ω‖^p) P ∧
      (∫ ω, ‖B s ω-B t ω‖^p ∂P) =
        brownianStandardAbsMoment p * |(s : ℝ)-(t : ℝ)|^(p/2) := by
  have hl := hB.hasLaw_sub s t
  have hm : Measurable (fun x : ℝ => ‖x‖^p) :=
    (Real.continuous_rpow_const hp.le).measurable.comp measurable_norm
  refine ⟨hl.integrable_comp (gaussianReal_norm_rpow_integrable _ p hp), ?_⟩
  have hh := hl.integral_comp hm.aestronglyMeasurable
  rw [gaussianReal_norm_rpow_moment _ p hp] at hh
  convert hh using 1
  · rfl
  · simp only [coe_nndist, Real.dist_eq]
    rfl

end ProSto.Brownian
