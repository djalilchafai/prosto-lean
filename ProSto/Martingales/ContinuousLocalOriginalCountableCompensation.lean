import ProSto.Martingales.ContinuousLocalOriginalCountableClockLocalizers
import ProSto.Martingales.ContinuousLocalRawStoppedLocal
import ProSto.Martingales.ContinuousLocalAuxiliaryClockLevelCompensation
import ProSto.Martingales.ContinuousLocalCompletedMartingaleReflection

/-! Internal compensation transport using derived raw-countably-valued localizers.
Actual adaptation suffices; no progressive/raw-continuous input coordinate
or completeness/right-continuity of the original filtration is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_original_countable_compensation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (U M A : ℝ≥0 → Ω → ℝ) (hU : StronglyAdapted F U)
    (hA : IsSourceContinuousQuadraticVariation F P M A)
    (X C : ℝ≥0 → NullMeasurableSpace Ω P → ℝ)
    (hi : IsSourceContinuousBracket (continuousLocalCompletedAugmentedFiltration P F) P.completion X C)
    (hxc : ∀ ω, Continuous (fun t => X t ω)) (hx0 : ∀ ω, X 0 ω=0)
    (hcc : ∀ ω, Continuous (fun t => C t ω)) (hc0 : ∀ ω, C 0 ω=0)
    (heA : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, A t ω=C t ω)
    (heU : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, U t ω=(X t ω)^2-C t ω) :
    IsSourceContinuousLocalMartingale F P U := by
  letI : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  obtain ⟨L,hCount,hDom⟩ := continuousLocal_originalCountableClockLocalizers_exists P F M A hA
  have huAdapt := hU
  have huCont : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) := by
    apply (continuousLocalCompletion_ae_iff P _).1
    filter_upwards [heU] with ω hω
    exact ((hxc ω).pow 2 |>.sub (hcc ω)).congr (fun t => (hω t).symm)
  have hu0 : U 0 =ᵐ[P] (fun _ => (0 : ℝ)) := by
    apply (continuousLocalCompletion_ae_iff P _).1
    filter_upwards [heU] with ω hω
    simpa only [hx0 ω,hc0 ω,zero_pow (by norm_num : (2 : ℕ)≠0),sub_zero] using hω 0
  have hu0int : Integrable (U 0) P := (integrable_zero Ω ℝ P).congr hu0.symm
  have hU0MG := martingale_const_fun F P (huAdapt 0) hu0int
  refine ⟨huAdapt,huCont,L,?_⟩
  intro n
  let τ := L.time n
  have hτ : IsStoppingTime F τ := L.stopping n
  have hsOrig : StronglyAdapted F (stoppedProcess U τ) := continuousLocal_countable_stopped_adapted F U hU τ hτ (hCount n)
  have hsBase : StronglyAdapted (continuousLocalCompletionFiltration P F)
      (fun t (ω : NullMeasurableSpace Ω P) => stoppedProcess U τ t ω) := hsOrig
  have hsAux : StronglyAdapted (continuousLocalCompletedAugmentedFiltration P F)
      (fun t (ω : NullMeasurableSpace Ω P) => stoppedProcess U τ t ω) := fun t =>
    (hsBase t).mono (brownianNullAugmentedFiltration_base_le P.completion
      (continuousLocalCompletionFiltration P F) t)
  have hTimeOrig := continuousLocal_originalClockLevelTime_eq_ae hA
  have hTimeAux := (continuousLocalCompletion_ae_iff P _).2 hTimeOrig
  have hle : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
      τ ω ≤ brownianLevelHittingTime C ((n : ℝ)+1) ω := by
    filter_upwards [(continuousLocalCompletion_ae_iff P _).2 hDom,hTimeAux,heA] with ω hd ht ha
    have heSet : {t : ℝ≥0 | A t ω=(n : ℝ)+1}={t : ℝ≥0 | C t ω=(n : ℝ)+1} := by
      ext t
      change A t ω=(n : ℝ)+1 ↔ C t ω=(n : ℝ)+1
      exact ⟨fun h => (ha t).symm.trans h,fun h => (ha t).trans h⟩
    have heHit : brownianLevelHittingTime A ((n : ℝ)+1) ω=
        brownianLevelHittingTime C ((n : ℝ)+1) ω := by
      unfold brownianLevelHittingTime
      rw [heSet]
    exact (hd n).trans_eq ((ht n).trans heHit)
  have hW := continuousLocal_auxiliaryClockLevel_compensation
    (continuousLocalCompletedAugmentedFiltration_complete P F) hi hxc hx0 hcc hc0 n
  have hτBase : IsStoppingTime (continuousLocalCompletionFiltration P F) τ := hτ
  have hτAux : IsStoppingTime (continuousLocalCompletedAugmentedFiltration P F) τ := fun t =>
    brownianNullAugmentedFiltration_base_le P.completion (continuousLocalCompletionFiltration P F) t _ (hτBase t)
  have hDouble := continuousLocal_raw_stopped_martingale P.completion
    (continuousLocalCompletedAugmentedFiltration P F) _ hW
    (continuousLocal_raw_stopped_continuous _ (fun ω => (hxc ω).pow 2 |>.sub (hcc ω))
      (brownianLevelHittingTime C ((n : ℝ)+1))) τ hτAux
  have heDouble : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t,
      stoppedProcess (stoppedProcess (fun t ω => (X t ω)^2-C t ω)
        (brownianLevelHittingTime C ((n : ℝ)+1))) τ t ω=stoppedProcess U τ t ω := by
    filter_upwards [hle,heU] with ω hl hu
    intro t
    erw [stoppedProcess_stoppedProcess']
    unfold stoppedProcess
    simp only [min_eq_left hl]
    exact (hu _).symm
  have hStopAux := hDouble.congr hsAux (fun t => heDouble.mono (fun ω hω => hω t))
  have hStopOrig := continuousLocal_martingale_of_completed_augmentation P F
    (stoppedProcess U τ) hsOrig hStopAux
  convert hStopOrig.sub hU0MG using 1
  rfl

end
end ProSto.Martingales
