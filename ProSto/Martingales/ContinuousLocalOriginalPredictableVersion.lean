import ProSto.Martingales.ContinuousLocalStrictPastPredictable
import ProSto.Martingales.ContinuousLocalDyadicLeftLiminfProcess
import ProSto.Martingales.ContinuousLocalVersionTransport

/-! Actual predictable versions on the original filtration, obtained from
strict-past samples. AE continuity yields simultaneous path equality. A source
QV clock has a chosen predictable representative with raw value zero at time
zero; no completeness, raw continuity, or supplied version contract is used.
This alone does not prove that its compensated square is locally a martingale. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_originalPredictableVersion {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  (liminf (fun n => (continuousLocal_strictPastStep M n t ω : EReal)) atTop).toReal

 theorem continuousLocal_originalPredictableVersion_predictable {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hm : StronglyAdapted F M) :
    IsStronglyPredictable F (continuousLocal_originalPredictableVersion M) := by
  have hs (n : ℕ) := continuousLocal_strictPastStep_predictable F M hm n
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  change StronglyMeasurable (fun p : ℝ≥0 × Ω => (liminf
    (fun n => (continuousLocal_strictPastStep M n p.1 p.2 : EReal)) atTop).toReal)
  have he (n : ℕ) : Measurable (fun p : ℝ≥0 × Ω =>
      (continuousLocal_strictPastStep M n p.1 p.2 : EReal)) :=
    (hs n).measurable.coe_real_ereal
  exact ((Measurable.liminf he).ereal_toReal).stronglyMeasurable

 theorem continuousLocal_originalPredictableVersion_zero {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (ω : Ω) : continuousLocal_originalPredictableVersion M 0 ω=M 0 ω := by
  simp [continuousLocal_originalPredictableVersion,continuousLocal_strictPastStep_zero]

 theorem continuousLocal_originalPredictableVersion_eq_ae {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, M t ω=continuousLocal_originalPredictableVersion M t ω := by
  filter_upwards [hc] with ω hω
  intro t
  by_cases ht : t=0
  · subst t
    exact (continuousLocal_originalPredictableVersion_zero M ω).symm
  · symm
    apply continuousLocal_real_liminf_toReal
    have hh := (hω.continuousAt.tendsto).comp (continuousLocal_strictPastCell_tendsto t)
    convert hh using 1
    funext n
    simp only [continuousLocal_strictPastStep, ite_eq_right ht, Function.comp_apply]

 theorem continuousLocal_actualQV_predictable_version {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {M A : ℝ≥0 → Ω → ℝ}
    (hA : IsSourceContinuousQuadraticVariation F P M A) :
    ∃ C : ℝ≥0 → Ω → ℝ, IsStronglyPredictable F C ∧ (∀ ω, C 0 ω=0) ∧
      IsSourceContinuousQuadraticVariation F P M C ∧
      ∀ᵐ ω ∂P, ∀ t, A t ω=C t ω := by
  classical
  let C : ℝ≥0 → Ω → ℝ := fun t ω => if t=0 then 0 else continuousLocal_originalPredictableVersion A t ω
  have hp := continuousLocal_originalPredictableVersion_predictable F A hA.adapted
  have hC : IsStronglyPredictable F C := by
    have hzero : MeasurableSet[F.predictable] {p : ℝ≥0 × Ω | p.1=0} := by
      convert (measurableSet_predictable_singleton_bot_prod
        (𝓕 := F) (MeasurableSet.univ : MeasurableSet[F 0] (univ : Set Ω))) using 1
      ext p
      simp
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact (measurable_const.ite hzero hp.measurable).stronglyMeasurable
  have he : ∀ᵐ ω ∂P, ∀ t, A t ω=C t ω := by
    filter_upwards [continuousLocal_originalPredictableVersion_eq_ae P A hA.continuous_ae,hA.zero_ae]
      with ω hω hz
    intro t
    by_cases ht : t=0
    · subst t
      simp [C,hz]
    · simpa only [C,ite_eq_right ht] using hω t
  exact ⟨C,hC,(fun ω => by simp [C]),
    continuousLocal_quadraticVariation_of_indistinguishable hA hC.stronglyAdapted
      (Eventually.of_forall (fun ω t => rfl)) he,he⟩

end
end ProSto.Martingales
