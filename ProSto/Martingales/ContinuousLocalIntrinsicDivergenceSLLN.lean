import ProSto.Martingales.ContinuousLocalIntrinsicClockLocalizationStage
import ProSto.Martingales.ContinuousLocalDyadicClockPathRatio

/-! The divergence-event SLLN for an actual intrinsic compensated-square
bracket, on the original probability space and filtration, with arbitrary
finite random initial value and only AE path continuity. Generic bracket
existence and equivalence with the source quadratic-variation object remain
OPEN; this is the existing-intrinsic-bracket prerequisite, not full source
closure by a supplied bracket-existence contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

/-- No original completeness, usualness, initial moments, raw-continuity,
Gaussian law, maximal envelope or convergence assertion is assumed. The
existing intrinsic bracket is explicit, and the conclusion is restricted to
its precise divergence event. -/
theorem continuousLocal_intrinsic_divergence_slln {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A : ℝ≥0 → Ω → ℝ) (hA : IsSourceContinuousBracket F P M A) :
    ∀ᵐ ω ∂P, sourceContinuousBracketDiverges A ω →
      Tendsto (fun t : ℝ≥0 => M t ω/A t ω) atTop (𝓝 0) := by
  letI : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  obtain ⟨X,C,hPair,hxc,hx0,hcc,hc0,hmono,he,hMart,hMom⟩ :=
    continuousLocal_intrinsic_clock_localization P F M A hA
  have hs := continuousLocal_raw_intrinsic_divergence_slln
    (continuousLocalCompletedAugmentedFiltration_complete P F) hPair hxc hx0 hcc hc0
  apply (continuousLocalCompletion_ae_iff P _).1
  filter_upwards [hs,he] with ω hω heω hdiv
  have hdivC : sourceContinuousBracketDiverges C ω := by
    have heq : (fun t : ℝ≥0 => C t ω)=(fun t : ℝ≥0 => A t ω) :=
      funext (fun t => (heω t).2.symm)
    change Tendsto (fun t : ℝ≥0 => C t ω) atTop atTop
    rw [heq]
    exact hdiv
  have hX := hω hdivC
  have hInit : Tendsto (fun t : ℝ≥0 => M 0 ω/A t ω) atTop (𝓝 0) :=
    hdiv.const_div_atTop (M 0 ω)
  have hadd := hX.add hInit
  have hfun : (fun t : ℝ≥0 => X t ω/C t ω+M 0 ω/A t ω)=
      (fun t : ℝ≥0 => M t ω/A t ω) := by
    funext t
    rw [← (heω t).1,← (heω t).2]
    ring
  simpa only [Pi.add_apply,hfun,add_zero] using hadd

end
end ProSto.Martingales
