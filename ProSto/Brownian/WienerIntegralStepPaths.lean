import ProSto.Brownian.WienerIntegralMartingale
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Continuous paths of the actual finite Brownian step integrals. A single
measurable null cover is removed from Brownian paths before constructing
continuous-map-valued random variables; fixed-time identities retain the
original Brownian process. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBm : ∀ t,Measurable (B t))

include hB hBm in
theorem sourceWiener_continuous_Brownian_representative :
    ∃ X : Ω → C(ℝ≥0,ℝ), Measurable X ∧ ∀ᵐ ω ∂P,∀ t,X ω t=B t ω := by
  classical
  obtain ⟨S,hbad,hS,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hB.cont)
  have hc (ω : Ω) (hω : ω∉S) : Continuous (fun t => B t ω) := by
    by_contra hn
    exact hω (hbad hn)
  let X : Ω → C(ℝ≥0,ℝ) := fun ω => if hω : ω∈S then 0 else ⟨fun t => B t ω,hc ω hω⟩
  refine ⟨X,ContinuousMap.measurable_iff_eval.mpr (fun t => ?_),?_⟩
  · have he : (fun ω => X ω t)=Sᶜ.indicator (B t) := by
      funext ω
      by_cases hω : ω∈S <;> simp [X,hω,Set.indicator]
    rw [he]
    exact (hBm t).indicator hS.compl
  · have hg : ∀ᵐ ω ∂P,ω∉S := by rw [ae_iff];simpa using hnull
    filter_upwards [hg] with ω hω
    intro t
    simp [X,hω]

def sourceWienerBrownianPath : Ω → C(ℝ≥0,ℝ) :=
  (sourceWiener_continuous_Brownian_representative P B hB hBm).choose

theorem sourceWienerBrownianPath_measurable : Measurable (sourceWienerBrownianPath P B hB hBm) :=
  (sourceWiener_continuous_Brownian_representative P B hB hBm).choose_spec.1

theorem sourceWienerBrownianPath_ae : ∀ᵐ ω ∂P,∀ t,sourceWienerBrownianPath P B hB hBm ω t=B t ω :=
  (sourceWiener_continuous_Brownian_representative P B hB hBm).choose_spec.2

def sourceWienerStepPath (a : SourceWienerStepCoefficients) (ω : Ω) : C(ℝ≥0,ℝ) :=
  Finsupp.linearCombination ℝ (fun t => (sourceWienerBrownianPath P B hB hBm ω).comp ⟨fun s => min s t,by fun_prop⟩) a

theorem sourceWienerStepPath_measurable (a : SourceWienerStepCoefficients) :
    Measurable (sourceWienerStepPath P B hB hBm a) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  simp only [sourceWienerStepPath,Finsupp.linearCombination_apply,Finsupp.sum,ContinuousMap.sum_apply,ContinuousMap.smul_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
  exact Finset.measurable_fun_sum _ fun u hu => ((ContinuousMap.measurable_eval (min t u)).comp
    (sourceWienerBrownianPath_measurable P B hB hBm)).const_smul (a u)

theorem sourceWienerStepPath_ae (a : SourceWienerStepCoefficients) (t : ℝ≥0) :
    (fun ω => sourceWienerStepPath P B hB hBm a ω t) =ᵐ[P]
      sourceWienerVariable P B hB (sourceWienerPast t (sourceWienerStepIntegrand a)) := by
  have hLp : sourceWienerIntegral P B hB (sourceWienerPast t (sourceWienerStepIntegrand a)) =
      ∑ u ∈ a.support,a u • sourceWienerBrownianLp P B hB (min t u) := by
    simp only [sourceWienerStepIntegrand,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
      sourceWienerPast_time,sourceWienerIntegral_time]
  have hterms (u : a.support) :
      ((a u • sourceWienerBrownianLp P B hB (min t u) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
        fun ω => a u * B (min t u) ω :=
    (Lp.coeFn_smul _ _).trans ((sourceWienerBrownianLp_ae P B hB (min t u)).fun_comp (fun x => a u*x))
  have hsum := Lp.coeFn_fun_finsetSum a.support (fun u => a u • sourceWienerBrownianLp P B hB (min t u))
  filter_upwards [sourceWienerBrownianPath_ae P B hB hBm,hsum,ae_all_iff.mpr hterms] with ω hp hs hu
  change _ = sourceWienerIntegral P B hB (sourceWienerPast t (sourceWienerStepIntegrand a)) ω
  rw [hLp,hs]
  simp only [sourceWienerStepPath,Finsupp.linearCombination_apply,Finsupp.sum,ContinuousMap.sum_apply,ContinuousMap.smul_apply,
    ContinuousMap.comp_apply,ContinuousMap.coe_mk,smul_eq_mul,hp]
  exact Finset.sum_congr rfl (fun u hu' => (hu ⟨u,hu'⟩).symm)

end ProSto.Brownian
