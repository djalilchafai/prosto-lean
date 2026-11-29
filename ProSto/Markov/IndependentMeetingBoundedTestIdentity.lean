import ProSto.Markov.IndependentMeetingPostContribution

/-! The printed bounded-real-test form of post-meeting cancellation in
`cv-aper`. Equal restricted coordinate laws imply equal integrable test
contributions, while no pointwise coalescence is asserted. -/
open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem independentMeeting_post_restricted_coordinate_laws
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (hK : R.transition=S.transition) (n : ℕ) :
    Measure.map (fun ω => (independentProductTrajectory S R ω n).1)
      ((S.measure.prod R.measure).restrict {ω | independentMeetingTime S R ω≤(n : WithTop ℕ)}) =
    Measure.map (fun ω => (independentProductTrajectory S R ω n).2)
      ((S.measure.prod R.measure).restrict {ω | independentMeetingTime S R ω≤(n : WithTop ℕ)}) := by
  have hX : Measurable (fun ω => (independentProductTrajectory S R ω n).1) :=
    measurable_fst.comp ((measurable_pi_apply n).comp (independentProductTrajectory_measurable S R))
  have hY : Measurable (fun ω => (independentProductTrajectory S R ω n).2) :=
    measurable_snd.comp ((measurable_pi_apply n).comp (independentProductTrajectory_measurable S R))
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply hX (measurableSet_singleton x),Measure.restrict_apply (hX (measurableSet_singleton x)),
    Measure.map_apply hY (measurableSet_singleton x),Measure.restrict_apply (hY (measurableSet_singleton x))]
  have hh := independentMeeting_post_contributions_equal S R hK n {x} (measurableSet_singleton x)
  convert hh using 1 <;> congr 1 <;> ext ω <;> simp [and_comm]

/-- Original bounded f contributions agree after the meeting. Integrability
is derived from its bound and the original probability measures. -/
theorem independentMeeting_bounded_test_post_identity
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (hK : R.transition=S.transition)
    (n : ℕ) (f : E → ℝ) (hbound : ∃ C : ℝ, 0≤C ∧ ∀ x, |f x|≤C) :
    Integrable (fun ω => f ((independentProductTrajectory S R ω n).1)) (S.measure.prod R.measure) ∧
    Integrable (fun ω => f ((independentProductTrajectory S R ω n).2)) (S.measure.prod R.measure) ∧
    (∫ ω, {ω | independentMeetingTime S R ω≤(n : WithTop ℕ)}.indicator
      (fun ω => f ((independentProductTrajectory S R ω n).1)) ω ∂S.measure.prod R.measure) =
    (∫ ω, {ω | independentMeetingTime S R ω≤(n : WithTop ℕ)}.indicator
      (fun ω => f ((independentProductTrajectory S R ω n).2)) ω ∂S.measure.prod R.measure) := by
  letI := S.probability
  letI := R.probability
  have hX : Measurable (fun ω => (independentProductTrajectory S R ω n).1) :=
    measurable_fst.comp ((measurable_pi_apply n).comp (independentProductTrajectory_measurable S R))
  have hY : Measurable (fun ω => (independentProductTrajectory S R ω n).2) :=
    measurable_snd.comp ((measurable_pi_apply n).comp (independentProductTrajectory_measurable S R))
  have hf : Measurable f := measurable_of_countable _
  obtain ⟨C,hC,hfC⟩ := hbound
  have hiX : Integrable (fun ω => f ((independentProductTrajectory S R ω n).1)) (S.measure.prod R.measure) :=
    (integrable_const C).mono' (hf.comp hX).aestronglyMeasurable (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hfC _)
  have hiY : Integrable (fun ω => f ((independentProductTrajectory S R ω n).2)) (S.measure.prod R.measure) :=
    (integrable_const C).mono' (hf.comp hY).aestronglyMeasurable (ae_of_all _ fun ω => by simpa only [Real.norm_eq_abs] using hfC _)
  refine ⟨hiX,hiY,?_⟩
  have ht := independentMeetingTime_isStoppingTime S R hK
  have hA : MeasurableSet {ω | independentMeetingTime S R ω≤(n : WithTop ℕ)} := ht.measurableSpace_le _ (ht.measurableSet_le' n)
  rw [integral_indicator hA,integral_indicator hA,
    ← integral_map hX.aemeasurable hf.aestronglyMeasurable,
    ← integral_map hY.aemeasurable hf.aestronglyMeasurable,
    independentMeeting_post_restricted_coordinate_laws S R hK n]

end ProSto.Markov
