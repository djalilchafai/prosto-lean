import ProSto.Poisson.PoissonFiniteUniformLaw
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The printed STU density is derived from actual sorting of iid uniforms,
using the factorial chamber decomposition. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

def poissonUniformSimplex (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {w | StrictMono w} ∩ Set.univ.pi (fun _ => Ioo 0 t)

def poissonUniformOrderDensity (n : ℕ) (t : ℝ) : (Fin n → ℝ) → ℝ≥0∞ :=
  (poissonUniformSimplex n t).indicator (fun _ => (n.factorial : ℝ≥0∞) * (ENNReal.ofReal t)⁻¹ ^ n)

theorem poissonUniformSimplex_measurable (n : ℕ) (t : ℝ) :
    MeasurableSet (poissonUniformSimplex n t) :=
  (poisson_strict_order_measurable n).inter (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)

theorem poisson_uniform_order_statistic_density (n : ℕ) (t : ℝ) (ht : 0 < t) :
    poissonUniformOrderStatisticLaw n t = volume.withDensity (poissonUniformOrderDensity n t) := by
  rw [poisson_uniform_sort_chamber n t ht, poisson_uniform_product_density n t ht,
    Measure.restrict_smul, Measure.restrict_restrict (poisson_strict_order_measurable n)]
  rw [poissonUniformOrderDensity, withDensity_indicator (poissonUniformSimplex_measurable n t),
    withDensity_const]
  change (n.factorial : ℕ) • ((ENNReal.ofReal t)⁻¹ ^ n • volume.restrict (poissonUniformSimplex n t)) = _
  rw [smul_comm]
  ext A hA
  simp only [Measure.smul_apply, nsmul_eq_mul, smul_eq_mul]
  ring

instance poissonUniformOrderStatisticLaw_probability (n : ℕ) (t : ℝ) [Fact (0 < t)] :
    IsProbabilityMeasure (poissonUniformOrderStatisticLaw n t) := by
  change IsProbabilityMeasure ((Measure.pi (fun _ : Fin n => poissonUniformIntervalLaw t)).map (poissonUniformSort n))
  infer_instance

theorem poissonUniformOrderDensity_measurable (n : ℕ) (t : ℝ) :
    Measurable (poissonUniformOrderDensity n t) :=
  measurable_const.indicator (poissonUniformSimplex_measurable n t)

end ProSto.Poisson
