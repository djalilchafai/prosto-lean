import ProSto.Brownian.BrownianNowhereDifferentiableFullSourceTheorem
import Mathlib.Probability.BrownianMotion.Basic

/-! Adapter for an actual standard Brownian process on its original space.
The main source endpoint also permits arbitrary initial values. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

 theorem brownianNowhere_of_isBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, ¬DifferentiableWithinAt ℝ
      (brownianNowhereRealExtension (fun t => B t ω)) (Ici 0) (s : ℝ) := by
  apply brownian_nowhere_differentiable_simultaneously P B hB.toIsPreBrownianReal.hasIndepIncrements
  intro s t hst
  have hh := hB.toIsPreBrownianReal.hasLaw_sub t s
  convert hh using 1
  apply congrArg (gaussianReal 0)
  apply NNReal.eq
  simp [Real.nndist_eq,abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ)≤t from hst)),NNReal.coe_sub hst]

end ProSto.Brownian
