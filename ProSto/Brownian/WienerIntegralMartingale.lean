import ProSto.Brownian.WienerIntegralBrownianConditional
import ProSto.Brownian.WienerIntegralTimeRestriction
import ProSto.Brownian.WienerIntegralGaussianLaw
import Mathlib.Probability.Martingale.Basic

/-! Conditional expectations of completed integrals are derived by continuity
from the original Brownian step sums. The adapted representative is chosen
by conditional expectation, so no completion of the underlying filtration
and no target conditional-integral premise is required. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBm : ∀ t,Measurable (B t))

theorem sourceWienerIntegral_conditional (s : ℝ≥0) (f : SourceWienerHilbert) :
    sourceWienerConditionalL2 P B hBm s (sourceWienerIntegral P B hB f) =
      sourceWienerIntegral P B hB (sourceWienerPast s f) := by
  refine sourceWienerStepIntegrand_dense.induction ?_ ?_ f
  · rintro x ⟨a,rfl⟩
    change ((sourceWienerConditionalL2 P B hBm s).comp (sourceWienerIntegral P B hB).toContinuousLinearMap) (sourceWienerStepIntegrand a) =
      ((sourceWienerIntegral P B hB).toContinuousLinearMap.comp (sourceWienerPast s)) (sourceWienerStepIntegrand a)
    simp only [sourceWienerStepIntegrand,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro t ht
    change a t • sourceWienerConditionalL2 P B hBm s (sourceWienerIntegral P B hB (sourceWienerTimeVector t)) =
      a t • sourceWienerIntegral P B hB (sourceWienerPast s (sourceWienerTimeVector t))
    rw [sourceWienerIntegral_time,sourceWienerConditionalL2_Brownian P B hB hBm,sourceWienerPast_time,sourceWienerIntegral_time]
  · exact isClosed_eq ((sourceWienerConditionalL2 P B hBm s).continuous.comp (sourceWienerIntegral P B hB).continuous)
      ((sourceWienerIntegral P B hB).continuous.comp (sourceWienerPast s).continuous)

def sourceWienerMartingale (f : SourceWienerHilbert) (t : ℝ≥0) : Ω → ℝ :=
  P[sourceWienerVariable P B hB f | sourceWienerIntegralFiltration B hBm t]

theorem sourceWienerMartingale_ae (f : SourceWienerHilbert) (t : ℝ≥0) :
    sourceWienerMartingale P B hB hBm f t =ᵐ[P] sourceWienerVariable P B hB (sourceWienerPast t f) := by
  have he := sourceWienerConditionalL2_ae P B hB hBm t (sourceWienerIntegral P B hB f)
  rw [sourceWienerIntegral_conditional P B hB hBm] at he
  exact he.symm

theorem sourceWienerMartingale_isMartingale (f : SourceWienerHilbert) :
    Martingale (sourceWienerMartingale P B hB hBm f) (sourceWienerIntegralFiltration B hBm) P := by
  letI := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  exact martingale_condExp _ _ _

end ProSto.Brownian
