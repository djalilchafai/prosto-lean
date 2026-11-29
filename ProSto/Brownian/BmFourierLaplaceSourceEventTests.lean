import ProSto.Brownian.BmFourierLaplaceSourceConditionalTests
import Mathlib.Probability.ConditionalProbability

/-! The printed bounded-past test argument, specialized to indicator tests
and retained on raw events, including null conditioning fibers. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem source_conditional_constant_setIntegral
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (g : Ω → E) (hg : Integrable g P) (c : E) (hc : P[g | m] =ᵐ[P] fun _ => c)
    (A : Set Ω) (hA : MeasurableSet[m] A) :
    (∫ ω in A, g ω ∂P) = P.real A • c := by
  calc
    _ = ∫ ω in A, P[g | m] ω ∂P := (setIntegral_condExp hm hg hA).symm
    _ = ∫ _ in A, c ∂P := integral_congr_ae (ae_restrict_of_ae hc)
    _ = _ := by simp [Measure.real_def]

theorem source_law_independent_of_restricted_images
    {Ω V : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace V]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω)
    (D : Ω → V) (hD : Measurable[mΩ] D) (ν : Measure V)
    (hraw : letI : MeasurableSpace Ω := mΩ
      ∀ A : Set Ω, MeasurableSet[m] A → (P.restrict A).map D=P A • ν) :
    letI : MeasurableSpace Ω := mΩ
    HasLaw D ν P ∧ Indep (MeasurableSpace.comap D inferInstance) m P := by
  letI : MeasurableSpace Ω := mΩ
  have hl : P.map D=ν := by
    simpa only [Measure.restrict_univ, measure_univ, one_smul] using hraw Set.univ MeasurableSet.univ
  refine ⟨⟨hD.aemeasurable, hl⟩, ?_⟩
  apply (Indep_iff _ _ P).mpr
  intro U A hU hA
  obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hU
  have h := congrArg (fun μ : Measure V => μ S) (hraw A hA)
  rw [Measure.map_apply hD hS, Measure.restrict_apply (hS.preimage hD), Measure.smul_apply] at h
  rw [← Measure.map_apply hD hS, hl]
  simpa only [smul_eq_mul, Set.inter_comm, mul_comm] using h

end ProSto.Brownian
