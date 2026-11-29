import ProSto.Gaussian.GaussianHeatKernelSmallTimeTest
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Gaussian heat laws: actual scaling, small-time law and semigroup

Source: `ch-gaussiennes.tex:chaleur` (i) and the semigroup in (iii).
The family is the actual scaled standard Gaussian; its characteristic
function identifies the source covariance t I. The long-time and heat-PDE
clauses are separate obligations, not premises of these results.
-/
open MeasureTheory ProbabilityTheory Filter Topology Classical
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace ProSto.Gaussian

def sourceHeatLaw (n : ℕ) (t : ℝ≥0) : Measure (EuclideanSpace ℝ (Fin n)) :=
  scaledStandardGaussian (t : ℝ)

instance sourceHeatLaw_probability (n : ℕ) (t : ℝ≥0) :
    IsProbabilityMeasure (sourceHeatLaw n t) := by
  unfold sourceHeatLaw scaledStandardGaussian
  infer_instance

theorem sourceHeatLaw_charFun (n : ℕ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    charFun (sourceHeatLaw n t) x = Complex.exp (-(t : ℝ) * ‖x‖ ^ 2 / 2) := by
  rw [sourceHeatLaw, scaledStandardGaussian, charFun_map_smul, charFun_stdGaussian]
  have hn : ‖Real.sqrt (t : ℝ) • x‖ ^ 2 = (t : ℝ) * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    exact congrArg (fun a : ℝ => a * ‖x‖ ^ 2) (Real.sq_sqrt t.property)
  congr 1
  rw [← Complex.ofReal_pow, hn]
  push_cast
  ring

/-- Identification with the original canonical N(0,t I) law. -/
theorem sourceHeatLaw_eq_multivariateGaussian (n : ℕ) (t : ℝ≥0) :
    sourceHeatLaw n t = multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  apply Measure.ext_of_charFun
  funext x
  rw [sourceHeatLaw_charFun]
  have hp : (((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))).PosSemidef :=
    Matrix.PosSemidef.one.smul t.property
  rw [charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin n))) hp]
  have hn : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      real_inner_self_eq_norm_sq x
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
  rw [hn]
  simp only [smul_eq_mul]
  congr 1
  push_cast
  ring

theorem sourceHeatLaw_zero (n : ℕ) : sourceHeatLaw n 0 = Measure.dirac 0 := by
  simp [sourceHeatLaw, scaledStandardGaussian]

/-- The source convolution identity includes both zero-time endpoints. -/
theorem sourceHeatLaw_convolution (n : ℕ) (s t : ℝ≥0) :
    (sourceHeatLaw n s) ∗ (sourceHeatLaw n t) = sourceHeatLaw n (s+t) := by
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_conv, sourceHeatLaw_charFun, sourceHeatLaw_charFun, sourceHeatLaw_charFun,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Actual small-time weak convergence along every nonnegative time sequence;
the source scaling representation is established by the family definition. -/
theorem sourceHeatLaw_smallTime (n : ℕ) (t : ℕ → ℝ≥0)
    (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun k => (sourceHeatLaw n (t k)).toProbabilityMeasure) atTop
      (𝓝 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hh := tendsto_scaledStandardGaussian_test (fun k => (t k : ℝ))
    (NNReal.continuous_coe.continuousAt.tendsto.comp ht) f f.continuous ‖f‖ (fun x => f.norm_coe_le_norm x)
  simpa only [sourceHeatLaw, Measure.coe_toProbabilityMeasure, integral_dirac] using hh

/-- The literal small-time limit over all nonnegative times. -/
theorem sourceHeatLaw_tendsto_zero (n : ℕ) :
    Tendsto (fun t : ℝ≥0 => (sourceHeatLaw n t).toProbabilityMeasure) (𝓝 0)
      (𝓝 (Measure.dirac (0 : EuclideanSpace ℝ (Fin n))).toProbabilityMeasure) := by
  apply tendsto_nhds_iff_seq_tendsto.mpr
  intro t ht
  exact sourceHeatLaw_smallTime n t ht

end ProSto.Gaussian
