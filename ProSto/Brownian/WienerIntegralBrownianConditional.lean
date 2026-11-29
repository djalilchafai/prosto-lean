import ProSto.Brownian.MBSLLNContinuousDoob
import ProSto.Brownian.WienerIntegralBrownianLp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Process.Filtration

/-! Conditional expectation of an original Brownian coordinate, onto its
whole natural past. This precedes conditional expectations of step integrals. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBm : ∀ t,Measurable (B t))

def sourceWienerIntegralFiltration : Filtration ℝ≥0 mΩ := Filtration.natural B (fun t => (hBm t).stronglyMeasurable)

include hB in
theorem sourceWienerBrownian_condExp (s t : ℝ≥0) :
    P[B t | sourceWienerIntegralFiltration B hBm s] =ᵐ[P] B (min s t) := by
  letI := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hstr (u : ℝ≥0) (hu : u ≤ s) : StronglyMeasurable[sourceWienerIntegralFiltration B hBm s] (B u) := by
    apply (comap_measurable (B u)).stronglyMeasurable.mono
    change MeasurableSpace.comap (B u) inferInstance ≤ ⨆ j ≤ s,MeasurableSpace.comap (B j) inferInstance
    exact le_iSup_of_le u (le_iSup_of_le hu le_rfl)
  by_cases hst : t ≤ s
  · rw [min_eq_right hst]
    exact Filter.Eventually.of_forall fun ω => congrFun
      (condExp_of_stronglyMeasurable (sourceWienerIntegralFiltration B hBm |>.le s) (hstr t hst) (hB.toIsPreBrownianReal.integrable_eval t)) ω
  · have hst : s ≤ t := le_of_not_ge hst
    rw [min_eq_left hst]
    have hzero := brownian_increment_condExp_past_eq_zero hB.toIsPreBrownianReal s t hst
      (Measurable.of_eval (fun u => (hBm (s+u)).sub (hBm s)))
      (Measurable.of_eval (fun u : Iic s => hBm u))
    rw [← Filtration.natural_eq_comap B (fun u => (hBm u).stronglyMeasurable) s] at hzero
    have hsub := condExp_sub (hB.toIsPreBrownianReal.integrable_eval t)
      (hB.toIsPreBrownianReal.integrable_eval s) (sourceWienerIntegralFiltration B hBm s)
    have hpast := condExp_of_stronglyMeasurable (sourceWienerIntegralFiltration B hBm |>.le s)
      (hstr s le_rfl) (hB.toIsPreBrownianReal.integrable_eval s)
    filter_upwards [hsub,hzero] with ω hs hz
    change P[B t | sourceWienerIntegralFiltration B hBm s] ω = B s ω
    change P[fun ω => B t ω-B s ω | sourceWienerIntegralFiltration B hBm s] ω = 0 at hz
    change P[B t-B s | sourceWienerIntegralFiltration B hBm s] ω = 0 at hz
    rw [hs] at hz
    simp only [Pi.sub_apply,hpast] at hz
    exact sub_eq_zero.mp hz

def sourceWienerConditionalL2 (s : ℝ≥0) : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P :=
  (lpMeas ℝ ℝ (sourceWienerIntegralFiltration B hBm s) 2 P).subtypeL.comp
    (condExpL2 ℝ ℝ (sourceWienerIntegralFiltration B hBm |>.le s))

include hB in
theorem sourceWienerConditionalL2_ae (s : ℝ≥0) (f : Lp ℝ 2 P) :
    sourceWienerConditionalL2 P B hBm s f =ᵐ[P] P[f | sourceWienerIntegralFiltration B hBm s] := by
  letI := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have he := (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := ℝ) (sourceWienerIntegralFiltration B hBm |>.le s)
  simp only [Lp.toLp_coeFn] at he
  exact he

theorem sourceWienerConditionalL2_Brownian (s t : ℝ≥0) :
    sourceWienerConditionalL2 P B hBm s (sourceWienerBrownianLp P B hB t) =
      sourceWienerBrownianLp P B hB (min s t) := by
  apply Lp.ext
  exact (sourceWienerConditionalL2_ae P B hB hBm s _).trans
    ((condExp_congr_ae (sourceWienerBrownianLp_ae P B hB t)).trans
      ((sourceWienerBrownian_condExp P B hB hBm s t).trans (sourceWienerBrownianLp_ae P B hB (min s t)).symm))

end ProSto.Brownian
