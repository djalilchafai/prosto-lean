import ProSto.Martingales.ContinuousLocalPastStepProgressive
import ProSto.Martingales.ContinuousLocalDyadicLeftLiminfProcess
import ProSto.Martingales.ContinuousLocalSourceDefinitions

/-! A concrete progressively measurable version on the original filtration,
constructed from actual past-held dyadic samples and finite-value totalization.
AE continuity proves simultaneous path equality. Raw continuity is not asserted;
actual stopped adaptation follows from progressive measurability instead. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 def continuousLocal_originalProgressiveVersion {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  (liminf (fun n => (continuousLocal_pastStep M n t ω : EReal)) atTop).toReal

 theorem continuousLocal_originalProgressiveVersion_progressive {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ)
    (hm : StronglyAdapted F M) :
    IsStronglyProgressive F (continuousLocal_originalProgressiveVersion M) := by
  intro T
  have hs (n : ℕ) := continuousLocal_pastStep_progressive F M hm n T
  letI : MeasurableSpace Ω := F T
  change StronglyMeasurable (fun p : Iic T × Ω => (liminf
    (fun n => (continuousLocal_pastStep M n p.1 p.2 : EReal)) atTop).toReal)
  have he (n : ℕ) : Measurable (fun p : Iic T × Ω =>
      (continuousLocal_pastStep M n p.1 p.2 : EReal)) :=
    (hs n).measurable.coe_real_ereal
  exact ((Measurable.liminf he).ereal_toReal).stronglyMeasurable

 theorem continuousLocal_originalProgressiveVersion_zero {Ω : Type*}
    (M : ℝ≥0 → Ω → ℝ) (ω : Ω) : continuousLocal_originalProgressiveVersion M 0 ω=M 0 ω := by
  simp [continuousLocal_originalProgressiveVersion,continuousLocal_pastStep_zero]

 theorem continuousLocal_originalProgressiveVersion_eq_ae {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, M t ω=continuousLocal_originalProgressiveVersion M t ω := by
  filter_upwards [hc] with ω hω
  intro t
  symm
  exact continuousLocal_real_liminf_toReal
    ((hω.continuousAt.tendsto).comp (continuousLocal_physicalDyadicCell_left_tendsto t))

 theorem continuousLocal_original_progressive_source_version {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : IsSourceContinuousLocalMartingale F P M) :
    IsStronglyProgressive F (continuousLocal_originalProgressiveVersion M) ∧
      IsSourceContinuousLocalMartingale F P (continuousLocal_originalProgressiveVersion M) ∧
      (∀ᵐ ω ∂P, ∀ t, M t ω=continuousLocal_originalProgressiveVersion M t ω) ∧
      ∀ ω, continuousLocal_originalProgressiveVersion M 0 ω=M 0 ω := by
  have hp := continuousLocal_originalProgressiveVersion_progressive F M hM.1
  have he := continuousLocal_originalProgressiveVersion_eq_ae P M hM.2.1
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => continuousLocal_originalProgressiveVersion M t ω) := by
    filter_upwards [hM.2.1,he] with ω hω heω
    exact hω.congr heω
  refine ⟨hp,⟨hp.stronglyAdapted,hc,?_⟩,he,continuousLocal_originalProgressiveVersion_zero M⟩
  obtain ⟨L,hL⟩ := hM.2.2
  refine ⟨L,?_⟩
  intro n
  have hs := hp.stronglyAdapted_stoppedProcess (L.stopping n)
  have hadapt : StronglyAdapted F (stoppedProcess
      (fun t ω => continuousLocal_originalProgressiveVersion M t ω-
        continuousLocal_originalProgressiveVersion M 0 ω) (L.time n)) := by
    intro t
    convert (hs t).sub ((hp.stronglyAdapted 0).mono (F.mono bot_le)) using 1
    funext ω
    rfl
  apply (hL n).congr hadapt
  intro t
  filter_upwards [he] with ω hω
  unfold stoppedProcess
  dsimp only
  rw [hω _,hω 0]

end
end ProSto.Martingales
