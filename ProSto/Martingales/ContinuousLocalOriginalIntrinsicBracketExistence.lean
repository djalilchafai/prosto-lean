import ProSto.Martingales.ContinuousLocalOriginalProgressiveCompensation
import ProSto.Martingales.ContinuousLocalOriginalProgressiveStopping
import ProSto.Martingales.ContinuousLocalOriginalQuadraticClockConstruction
import ProSto.Martingales.ContinuousLocalIntrinsicBracketActualQV

/-! Generic intrinsic bracket existence on the actual arbitrary original
filtration. The actual clock localizers, progressive coordinates, auxiliary
compensation and reflection data are constructed from primitive continuous
local-martingale inputs. No completeness/right-continuity, moments, bracket,
clock, isometry or convergence contract is a primitive endpoint premise.
The distinct fixed-RAW-clock reverse question is not asserted here. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_original_intrinsicBracket_exists {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P M A ∧
      IsSourceContinuousQuadraticVariation F P M A := by
  letI : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  let N := continuousLocal_originalProgressiveVersion M
  have hNv := continuousLocal_original_progressive_source_version P F M hM
  have hNp : IsStronglyProgressive F N := hNv.1
  have hNs : IsSourceContinuousLocalMartingale F P N := hNv.2.1
  have heMN : ∀ᵐ ω ∂P, ∀ t, M t ω=N t ω := hNv.2.2.1
  obtain ⟨A,hAQ,_⟩ := continuousLocal_original_quadratic_clock_exists P F N hNs
  let D := continuousLocal_originalProgressiveVersion A
  have hDp : IsStronglyProgressive F D := continuousLocal_originalProgressiveVersion_progressive F A hAQ.adapted
  have heAD : ∀ᵐ ω ∂P, ∀ t, A t ω=D t ω := continuousLocal_originalProgressiveVersion_eq_ae P A hAQ.continuous_ae
  have hDQ : IsSourceContinuousQuadraticVariation F P N D :=
    continuousLocal_quadraticVariation_of_indistinguishable hAQ hDp.stronglyAdapted
      (Eventually.of_forall (fun ω t => rfl)) heAD
  obtain ⟨X,C,hi,hq,hxc,hx0,hcc,hc0,hcm,heN⟩ :=
    continuousLocal_completed_global_quadratic_pair P F N hNs
  have hQD := continuousLocalNullAugmentation_quadraticVariation P.completion
    (continuousLocalCompletionFiltration P F) (continuousLocalCompletion_quadraticVariation P F hDQ)
  have hQC := continuousLocal_actualQV_of_centered_paths hq heN
  have heDC := hQD.indistinguishable hQC
  let U : ℝ≥0 → Ω → ℝ := fun t ω => (N t ω-N 0 ω)^2-D t ω
  have hN0p : IsStronglyProgressive F (fun _ ω => N 0 ω) := fun t =>
    ((hNp.stronglyAdapted 0).mono (F.mono bot_le)).comp_measurable measurable_snd
  have hUp : IsStronglyProgressive F U := by
    have hcenter := hNp.sub hN0p
    simpa only [U,pow_two] using (hcenter.mul hcenter).sub hDp
  have heU : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t,
      U t ω=(X t ω)^2-C t ω := by
    filter_upwards [heN,heDC] with ω hn hd
    intro t
    dsimp only [U]
    rw [hn t,hd t]
  have hUs := continuousLocal_original_progressive_compensation P F U N D hUp hDQ
    X C hi hxc hx0 hcc hc0 heDC heU
  have hDI : IsSourceContinuousBracket F P N D :=
    ⟨hNs,hDQ.adapted,hDQ.continuous_ae,hDQ.zero_ae,hDQ.monotone_ae,hUs⟩
  obtain ⟨B,hBI,_⟩ := continuousLocal_intrinsic_exists_of_indistinguishable M N D hM hDI heMN
  exact ⟨B,hBI,continuousLocal_intrinsicBracket_actualQV P F M B hBI⟩

end
end ProSto.Martingales
