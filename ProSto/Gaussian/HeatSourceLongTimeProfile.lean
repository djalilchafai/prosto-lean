import ProSto.Gaussian.HeatSourceDensity

/-!
# Source long-time dominated-convergence calculation

The unnormalized heat profiles converge to one against every finite measure
and bounded continuous test. The original bounded-set conditional law will
use this with restricted Lebesgue measure and cancel the density prefactor.
-/
open MeasureTheory ProbabilityTheory Filter Topology Classical
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Gaussian

def sourceHeatProfile (n : ℕ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-‖x‖ ^ 2 / (2 * (t : ℝ)))

theorem sourceHeatProfile_bounds (n : ℕ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    0 < sourceHeatProfile n t x ∧ sourceHeatProfile n t x ≤ 1 := by
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (mul_nonneg (by norm_num) t.property)

theorem sourceHeatProfile_continuous (n : ℕ) (t : ℝ≥0) :
    Continuous (sourceHeatProfile n t) := by
  unfold sourceHeatProfile
  fun_prop

theorem sourceHeatProfile_tendsto_one (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t : ℝ≥0 => sourceHeatProfile n t x) atTop (𝓝 1) := by
  have ht : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hden : Tendsto (fun t : ℝ≥0 => 2 * (t : ℝ)) atTop atTop :=
    ht.const_mul_atTop (by norm_num)
  have hq : Tendsto (fun t : ℝ≥0 => -‖x‖ ^ 2 / (2 * (t : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  simpa only [sourceHeatProfile, Real.exp_zero, Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hq

/-- Source DCT for numerator and denominator, with one fixed finite measure.
No supplied limit or heat-law identity is among the assumptions. -/
theorem sourceHeatProfile_integral_tendsto (n : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun t : ℝ≥0 => ∫ x, f x * sourceHeatProfile n t x ∂μ) atTop
      (𝓝 (∫ x, f x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Filter.Eventually.of_forall fun t =>
      (hf.mul (sourceHeatProfile_continuous n t)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun x => by
      have hqnorm : ‖sourceHeatProfile n t x‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_pos (sourceHeatProfile_bounds n t x).1]
        exact (sourceHeatProfile_bounds n t x).2
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hqnorm (norm_nonneg _)).trans
        (by simpa only [mul_one] using hC x)
  · exact integrable_const C
  · exact Filter.Eventually.of_forall fun x => by
      simpa only [mul_one] using tendsto_const_nhds.mul (sourceHeatProfile_tendsto_one n x)

end ProSto.Gaussian
