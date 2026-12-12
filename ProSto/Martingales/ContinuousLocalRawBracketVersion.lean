import ProSto.Martingales.ContinuousLocalIntrinsicVersionTransport
import ProSto.Martingales.ContinuousLocalNullAugmentation

/-! Joint actual raw-continuous versions of an existing intrinsic bracket
pair. One common null set preserves the pathwise zero/monotone clock fields.
This is version transport, not bracket existence for arbitrary martingales. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_raw_intrinsic_pair_aux {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (hF : BrownianCompleteFiltration P F) (hA : IsSourceContinuousBracket F P M A) :
    ∃ N C : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P N C ∧
      (∀ ω, Continuous (fun t => N t ω)) ∧
      (∀ ω, Continuous (fun t => C t ω)) ∧ (∀ ω, C 0 ω=0) ∧
      (∀ ω, Monotone (fun t => C t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, M t ω=N t ω ∧ A t ω=C t ω) := by
  classical
  let good : Ω → Prop := fun ω => Continuous (fun t => M t ω) ∧
    Continuous (fun t => A t ω) ∧ A 0 ω=0 ∧ Monotone (fun t => A t ω)
  have hg : ∀ᵐ ω ∂P, good ω := by
    filter_upwards [hA.local_martingale.2.1,hA.continuous_ae,hA.zero_ae,hA.monotone_ae]
      with ω hm ha hz hi
    exact ⟨hm,ha,hz,hi⟩
  obtain ⟨E,hsub,hEm,hE⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  have hE0 : MeasurableSet[F 0] E := hF E hE
  let N : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ E then 0 else M t ω
  let C : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ E then 0 else A t ω
  have hn : StronglyAdapted F N := by
    intro t
    exact (measurable_const.ite (F.mono bot_le E hE0) (hA.local_martingale.1 t).measurable).stronglyMeasurable
  have hc : StronglyAdapted F C := by
    intro t
    exact (measurable_const.ite (F.mono bot_le E hE0) (hA.adapted t).measurable).stronglyMeasurable
  have hgood (ω : Ω) (hω : ω ∉ E) : good ω := by
    by_contra hb
    exact hω (hsub hb)
  have hnc (ω : Ω) : Continuous (fun t => N t ω) := by
    by_cases hω : ω ∈ E
    · simpa only [N,ite_eq_left hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
    · simpa only [N,ite_eq_right hω] using (hgood ω hω).1
  have hcc (ω : Ω) : Continuous (fun t => C t ω) := by
    by_cases hω : ω ∈ E
    · simpa only [C,ite_eq_left hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
    · simpa only [C,ite_eq_right hω] using (hgood ω hω).2.1
  have hc0 (ω : Ω) : C 0 ω=0 := by
    by_cases hω : ω ∈ E
    · simp [C,hω]
    · simpa only [C,ite_eq_right hω] using (hgood ω hω).2.2.1
  have hmono (ω : Ω) : Monotone (fun t => C t ω) := by
    by_cases hω : ω ∈ E
    · simpa only [C,ite_eq_left hω] using (monotone_const : Monotone (fun _ : ℝ≥0 => (0 : ℝ)))
    · simpa only [C,ite_eq_right hω] using (hgood ω hω).2.2.2
  have he : ∀ᵐ ω ∂P, ∀ t, M t ω=N t ω ∧ A t ω=C t ω := by
    have hne : ∀ᵐ ω ∂P, ω ∉ E := by apply ae_iff.mpr; simpa using hE
    filter_upwards [hne] with ω hω
    intro t
    simp [N,C,hω]
  exact ⟨N,C,continuousLocal_intrinsicBracket_of_indistinguishable hA hn hc hnc hcc
    (he.mono (fun ω hω t => (hω t).1)) (he.mono (fun ω hω t => (hω t).2)),hnc,hcc,hc0,hmono,he⟩

/-- The original probability and filtration need no completeness hypothesis.
The genuine auxiliary complete filtration is constructed from those inputs. -/
theorem continuousLocal_completed_intrinsic_pair {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    {M A : ℝ≥0 → Ω → ℝ} (hA : IsSourceContinuousBracket F P M A) :
    ∃ N C : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
      IsSourceContinuousBracket (continuousLocalCompletedAugmentedFiltration P F) P.completion N C ∧
      (∀ ω, Continuous (fun t => N t ω)) ∧
      (∀ ω, Continuous (fun t => C t ω)) ∧ (∀ ω, C 0 ω=0) ∧
      (∀ ω, Monotone (fun t => C t ω)) ∧
      (∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, M t ω=N t ω ∧ A t ω=C t ω) := by
  let : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  apply continuousLocal_raw_intrinsic_pair_aux
    (continuousLocalCompletedAugmentedFiltration_complete P F)
  exact continuousLocalNullAugmentation_intrinsicBracket P.completion (continuousLocalCompletionFiltration P F)
    (continuousLocalCompletion_intrinsicBracket P F hA)

end
end ProSto.Martingales
