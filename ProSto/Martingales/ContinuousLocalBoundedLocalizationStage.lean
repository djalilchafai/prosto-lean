import ProSto.Martingales.ContinuousLocalLevelLocalizers
import ProSto.Martingales.ContinuousLocalGenericTransportStage
import ProSto.Martingales.ContinuousLocalSourceInitialShift

/-! Derived bounded localization for the full original AE-continuous class.
The original space is neither assumed complete nor assumed to admit a raw
continuous version. Its actual completion and null augmentation construct the
auxiliary version, and actual level hits construct the bounded martingales.
This prerequisite does not assert bracket existence or the source SLLN. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

/-- The centered original process has an indistinguishable auxiliary version
with actual bounded true-martingale level localizers. Arbitrary finite initial
values are retained; no initial moments, usualness, stopping or bound contracts
are endpoint assumptions. -/
theorem continuousLocal_completed_bounded_localization {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hM : IsSourceContinuousLocalMartingale F P M) :
    ∃ X : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
      IsSourceContinuousLocalMartingale (continuousLocalCompletedAugmentedFiltration P F) P.completion X ∧
      (∀ ω, Continuous (fun t => X t ω)) ∧ (∀ ω, X 0 ω=0) ∧
      (∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, M t ω-M 0 ω=X t ω) ∧
      ∃ L : SourceContinuousLocalizingSequence (continuousLocalCompletedAugmentedFiltration P F) P.completion,
        (∀ n, Martingale (stoppedProcess X (L.time n))
          (continuousLocalCompletedAugmentedFiltration P F) P.completion) ∧
        (∀ n t ω, |stoppedProcess X (L.time n) t ω| ≤ (n : ℝ)+1) := by
  letI : IsProbabilityMeasure P.completion := ProSto.Brownian.brownian_completion_isProbability P
  obtain ⟨N,hn,hnc,hnl,he⟩ := continuousLocal_completed_raw_continuous_version P F M hM
  let X : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := fun t ω => N t ω-N 0 ω
  have hx : IsSourceContinuousLocalMartingale
      (continuousLocalCompletedAugmentedFiltration P F) P.completion X := by
    simpa only [X,sub_eq_add_neg] using continuousSourceLocal_initial_shift hnl
      (fun ω => -N 0 ω) (hn 0).neg
  have hxc (ω : NullMeasurableSpace Ω P) : Continuous (fun t => X t ω) :=
    (hnc ω).sub continuous_const
  have hx0 (ω : NullMeasurableSpace Ω P) : X 0 ω=0 := sub_self _
  refine ⟨X,hx,hxc,hx0,?_,?_⟩
  · filter_upwards [he] with ω hω
    intro t
    rw [hω t,hω 0]
  · let L := continuousLocal_levelLocalizers
      (continuousLocalCompletedAugmentedFiltration_complete P F) hx hxc hx0
    refine ⟨L,?_,?_⟩
    · intro n
      exact continuousLocal_level_stopped_martingale
        (continuousLocalCompletedAugmentedFiltration_complete P F) hx hxc hx0 n
    · intro n t ω
      simpa only [L,continuousLocal_levelLocalizers] using continuousLocal_level_stopped_bound hxc hx0 n t ω

end
end ProSto.Martingales
