import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! The second-order characteristic expansion with the actual first and
second moments, without a higher-moment or moment-generating-function premise.
The second moment, rather than the centered variance, controls compound-Poisson
fluctuations. -/
open MeasureTheory ProbabilityTheory Filter Complex Set
open scoped Topology
noncomputable section
namespace ProSto.Poisson

theorem insuranceCompoundPoisson_charFun_taylor
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) :
    (fun u : ℝ => charFun ν u -
      (1 + (∫ x, x ∂ν : ℝ) * u * I - (∫ x, x^2 ∂ν : ℝ) * u^2 / 2))
      =o[𝓝 0] (fun u : ℝ => u^2) := by
  have ht (u : ℝ) : taylorWithinEval (charFun ν) 2 univ 0 u =
      1 + (∫ x, x ∂ν : ℝ) * u * I - (∫ x, x^2 ∂ν : ℝ) * u^2 / 2 := by
    simpa only [Measure.map_id, Pi.pow_apply, id_eq] using
      taylorWithinEval_charFun_two_zero (X := id) aemeasurable_id
        (by simpa only [Measure.map_id] using hν) u
  have h := taylor_isLittleO_univ (x₀ := 0) (contDiff_charFun hν)
  simpa only [ht, sub_zero] using h

end ProSto.Poisson
