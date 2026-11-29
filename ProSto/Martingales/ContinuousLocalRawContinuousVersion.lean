import ProSto.Martingales.ContinuousLocalNullAugmentation
import ProSto.Martingales.ContinuousLocalVersionTransport

/-! An actual adapted everywhere-continuous version on the constructed
auxiliary space. The original source needs only AE continuity; neither
completeness nor an everywhere-continuous version is a caller premise. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

/-- Auxiliary construction under a complete filtration. Its completeness
will be derived from the original measure in the wrapper below. -/
theorem continuousLocal_raw_continuous_version_aux (hF : BrownianCompleteFiltration P F)
    (hM : IsSourceContinuousLocalMartingale F P M) :
    ∃ N : ℝ≥0 → Ω → ℝ, StronglyAdapted F N ∧
      (∀ ω, Continuous (fun t => N t ω)) ∧ IsSourceContinuousLocalMartingale F P N ∧
      (∀ᵐ ω ∂P, ∀ t, M t ω=N t ω) := by
  classical
  obtain ⟨E,hsub,hEm,hE⟩ := exists_measurable_superset_of_null (ae_iff.mp hM.2.1)
  have hE0 : MeasurableSet[F 0] E := hF E hE
  let N : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ E then 0 else M t ω
  have hn : StronglyAdapted F N := by
    intro t
    exact (measurable_const.ite (F.mono bot_le E hE0) (hM.1 t).measurable).stronglyMeasurable
  have hnc (ω : Ω) : Continuous (fun t => N t ω) := by
    by_cases hω : ω ∈ E
    · have hp : (fun t => N t ω)=(fun _ : ℝ≥0 => (0 : ℝ)) := by funext t; simp [N,hω]
      rw [hp]
      exact continuous_const
    · have hc : Continuous (fun t => M t ω) := by
        by_contra hbad
        exact hω (hsub hbad)
      have hp : (fun t => N t ω)=(fun t => M t ω) := by funext t; simp [N,hω]
      rwa [hp]
  have he : ∀ᵐ ω ∂P, ∀ t, M t ω=N t ω := by
    have hne : ∀ᵐ ω ∂P, ω ∉ E := by apply ae_iff.mpr; simpa using hE
    filter_upwards [hne] with ω hω
    intro t
    simp [N,hω]
  exact ⟨N,hn,hnc,continuousLocal_isLocal_of_indistinguishable hM hn hnc he,he⟩

/-- Original arbitrary probability/filtration inputs produce an actual
raw-continuous adapted local-martingale version on their constructed
completion and null augmentation. Original AE path statements transport
back by continuousLocalCompletion_ae_iff; no usualness hypothesis is added. -/
theorem continuousLocal_completed_raw_continuous_version (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hM : IsSourceContinuousLocalMartingale F P M) :
    ∃ N : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
      StronglyAdapted (continuousLocalCompletedAugmentedFiltration P F) N ∧
      (∀ ω, Continuous (fun t => N t ω)) ∧
      IsSourceContinuousLocalMartingale (continuousLocalCompletedAugmentedFiltration P F) P.completion N ∧
      (∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, M t ω=N t ω) := by
  exact continuousLocal_raw_continuous_version_aux
    (continuousLocalCompletedAugmentedFiltration_complete P F)
    (continuousLocalCompletedAugmentation_isLocal P F hM)

end
end ProSto.Martingales
