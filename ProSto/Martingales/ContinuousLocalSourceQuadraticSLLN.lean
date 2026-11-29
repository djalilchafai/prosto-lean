import ProSto.Martingales.ContinuousLocalOriginalQuadraticClockConstruction
import ProSto.Martingales.ContinuousLocalIntrinsicDivergenceSLLN

/-! Original-space divergence-event SLLN with a genuinely constructed
source quadratic clock, for the unrestricted continuous-local source class.
No bracket-existence, moment, Gaussian, completeness, clock-limit or SLLN
contract is an input. Interpretation of the general source bracket is
through its actual strict-mesh quadratic-variation interface and the proved
identification with the auxiliary intrinsic clock. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_source_slln_with_constructed_clock {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsSourceContinuousQuadraticVariation F P M A ∧
      ∀ᵐ ω ∂P, sourceContinuousBracketDiverges A ω →
        Tendsto (fun t : ℝ≥0 => M t ω/A t ω) atTop (𝓝 0) := by
  letI : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  obtain ⟨A,hA,X,C,hi,hq,heM,heA⟩ := continuousLocal_original_quadratic_clock_exists P F M hM
  have h0base : StronglyMeasurable[(continuousLocalCompletionFiltration P F) 0]
      (fun ω : NullMeasurableSpace Ω P => M 0 ω) := hM.1 0
  have h0 : StronglyMeasurable[(continuousLocalCompletedAugmentedFiltration P F) 0]
      (fun ω : NullMeasurableSpace Ω P => M 0 ω) :=
    h0base.mono (brownianNullAugmentedFiltration_base_le P.completion (continuousLocalCompletionFiltration P F) 0)
  have hshift := continuousSourceBracket_initial_shift hi (fun ω => M 0 ω) h0
  have hs := continuousLocal_intrinsic_divergence_slln P.completion
    (continuousLocalCompletedAugmentedFiltration P F) (fun t ω => X t ω+M 0 ω) C hshift
  refine ⟨A,hA,?_⟩
  apply (continuousLocalCompletion_ae_iff P _).1
  filter_upwards [hs,heM,heA] with ω hsω hmω haω
  intro hdiv
  have hdivC : sourceContinuousBracketDiverges C ω := by
    have heq : (fun t : ℝ≥0 => C t ω)=(fun t : ℝ≥0 => A t ω) := funext (fun t => (haω t).symm)
    change Tendsto (fun t : ℝ≥0 => C t ω) atTop atTop
    rw [heq]
    exact hdiv
  have hlim := hsω hdivC
  have heq : (fun t : ℝ≥0 => (X t ω+M 0 ω)/C t ω)=(fun t : ℝ≥0 => M t ω/A t ω) := by
    funext t
    rw [haω t]
    congr 1
    linarith [hmω t]
  rw [heq] at hlim
  exact hlim

 theorem continuousLocal_actualQV_divergence_slln {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M)
    (hA : IsSourceContinuousQuadraticVariation F P M A) :
    ∀ᵐ ω ∂P, sourceContinuousBracketDiverges A ω →
      Tendsto (fun t : ℝ≥0 => M t ω/A t ω) atTop (𝓝 0) := by
  obtain ⟨C,hC,hs⟩ := continuousLocal_source_slln_with_constructed_clock P F M hM
  filter_upwards [hA.indistinguishable hC,hs] with ω heω hsω
  intro hdiv
  have heq : (fun t : ℝ≥0 => C t ω)=(fun t : ℝ≥0 => A t ω) := funext (fun t => (heω t).symm)
  have hdivC : sourceContinuousBracketDiverges C ω := by
    change Tendsto (fun t : ℝ≥0 => C t ω) atTop atTop
    rw [heq]
    exact hdiv
  have hlim := hsω hdivC
  have hratio : (fun t : ℝ≥0 => M t ω/C t ω)=(fun t : ℝ≥0 => M t ω/A t ω) := by
    funext t
    rw [heω t]
  rw [hratio] at hlim
  exact hlim

end
end ProSto.Martingales
