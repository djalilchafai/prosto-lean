import ProSto.Martingales.ContinuousLocalRawBracketVersion
import ProSto.Martingales.ContinuousLocalClockLevelMartingale
import ProSto.Martingales.ContinuousLocalSourceInitialShift

/-! Original-space intrinsic-bracket inputs construct auxiliary clock-level
true martingales and finite energy bounds. No original completeness, raw
continuity, initial moment or clock-localization contract is imposed. Generic
bracket existence, intrinsic/QV equivalence and the full French SLLN remain
separate open obligations. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

/-- Actual clock hits form a localizing sequence even if the bracket stays
finite: empty hit sets remain infinity, and compact path bounds imply escape. -/
def continuousLocal_intrinsicClockLocalizers {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (hcomplete : BrownianCompleteFiltration P F) (hA : IsSourceContinuousBracket F P M A)
    (hcA : ∀ ω, Continuous (fun t => A t ω)) (hA0 : ∀ ω, A 0 ω=0) :
    SourceContinuousLocalizingSequence F P where
  time := fun n => brownianLevelHittingTime A ((n : ℝ)+1)
  stopping := fun n => brownianLevelHittingTime_isStoppingTime P F hcomplete A
    (fun t => (hA.adapted t).measurable) (Eventually.of_forall hcA) _
  monotone_ae := Eventually.of_forall (fun ω n m hnm =>
    continuousLocal_level_hit_mono A ω (hcA ω) (hA0 ω) _ _ (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hnm 1))
  diverges_ae := Eventually.of_forall (fun ω t => continuousLocal_level_times_escape A ω (hcA ω) t)

theorem continuousLocal_intrinsic_clock_localization {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A : ℝ≥0 → Ω → ℝ) (hA : IsSourceContinuousBracket F P M A) :
    ∃ X C : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
      IsSourceContinuousBracket (continuousLocalCompletedAugmentedFiltration P F) P.completion X C ∧
      (∀ ω, Continuous (fun t => X t ω)) ∧ (∀ ω, X 0 ω=0) ∧
      (∀ ω, Continuous (fun t => C t ω)) ∧ (∀ ω, C 0 ω=0) ∧
      (∀ ω, Monotone (fun t => C t ω)) ∧
      (∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, M t ω-M 0 ω=X t ω ∧ A t ω=C t ω) ∧
      (∀ n : ℕ, Martingale (stoppedProcess X (brownianLevelHittingTime C ((n : ℝ)+1)))
        (continuousLocalCompletedAugmentedFiltration P F) P.completion) ∧
      (∀ (n : ℕ) (t : ℝ≥0),
        MemLp (stoppedProcess X (brownianLevelHittingTime C ((n : ℝ)+1)) t) 2 P.completion ∧
        (∫ ω, (stoppedProcess X (brownianLevelHittingTime C ((n : ℝ)+1)) t ω)^2 ∂P.completion) ≤ (n : ℝ)+1) := by
  letI : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  obtain ⟨N,C,hPair,hnc,hcc,hc0,hmono,he⟩ := continuousLocal_completed_intrinsic_pair P F hA
  let X : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := fun t ω => N t ω-N 0 ω
  have hx : IsSourceContinuousBracket (continuousLocalCompletedAugmentedFiltration P F) P.completion X C := by
    simpa only [X,sub_eq_add_neg] using continuousSourceBracket_initial_shift hPair
      (fun ω => -N 0 ω) (hPair.local_martingale.1 0).neg
  have hxc (ω : NullMeasurableSpace Ω P) : Continuous (fun t => X t ω) :=
    (hnc ω).sub continuous_const
  have hx0 (ω : NullMeasurableSpace Ω P) : X 0 ω=0 := sub_self _
  refine ⟨X,C,hx,hxc,hx0,hcc,hc0,hmono,?_,?_,?_⟩
  · filter_upwards [he] with ω hω
    intro t
    refine ⟨?_,(hω t).2⟩
    change M t ω-M 0 ω=N t ω-N 0 ω
    rw [(hω t).1,(hω 0).1]
  · intro n
    exact continuousLocal_clockLevel_martingale
      (continuousLocalCompletedAugmentedFiltration_complete P F) hx hxc hx0 hcc hc0 n
  · intro n t
    exact continuousLocal_clockLevel_secondMoment
      (continuousLocalCompletedAugmentedFiltration_complete P F) hx hxc hx0 hcc hc0 n t

end
end ProSto.Martingales
