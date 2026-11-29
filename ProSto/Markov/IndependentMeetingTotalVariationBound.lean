import ProSto.Markov.IndependentMeetingBoundedTestIdentity
import ProSto.Appendices.SourceTotalVariationFormulas

/-! Source `cv-aper`: post-meeting cancellation leaves only survival-event
contributions. The attained source TV set (equivalently its bounded sign test)
gives TV(law X_n,law Y_n)≤P(T_C>n), without a coalescence hypothesis. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem coupling_probability_set_difference_bound
    {Ξ : Type*} [MeasurableSpace Ξ] (P : Measure Ξ) [IsProbabilityMeasure P]
    (U V A : Set Ξ) (hA : MeasurableSet A) (hcancel : P (U∩A)=P (V∩A)) :
    |(P U).toReal-(P V).toReal|≤(P Aᶜ).toReal := by
  have hu := congrArg ENNReal.toReal (measure_inter_add_diff (μ := P) U hA)
  have hv := congrArg ENNReal.toReal (measure_inter_add_diff (μ := P) V hA)
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hu hv
  have he := congrArg ENNReal.toReal hcancel
  have hU : (P (U\A)).toReal≤(P Aᶜ).toReal := ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono (by intro ω hω; exact hω.2))
  have hV : (P (V\A)).toReal≤(P Aᶜ).toReal := ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono (by intro ω hω; exact hω.2))
  have hUn : 0≤(P (U\A)).toReal := ENNReal.toReal_nonneg
  have hVn : 0≤(P (V\A)).toReal := ENNReal.toReal_nonneg
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The exact printed coupling inequality for the genuinely independent
copies, with both original marginal laws retained. -/
theorem independentMeeting_totalVariation_bound
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (hK : R.transition=S.transition) (n : ℕ) :
    ProSto.Appendices.sourceTotalVariation
      (Measure.map (fun ω => S.trajectory ω n) S.measure)
      (Measure.map (fun ω => R.trajectory ω n) R.measure) ≤
      ((S.measure.prod R.measure) {ω | (n : WithTop ℕ)< independentMeetingTime S R ω}).toReal := by
  letI := S.probability
  letI := R.probability
  let P := S.measure.prod R.measure
  let X : Ω×Ω' → E := fun ω => (independentProductTrajectory S R ω n).1
  let Y : Ω×Ω' → E := fun ω => (independentProductTrajectory S R ω n).2
  have hX : Measurable X := measurable_fst.comp ((measurable_pi_apply n).comp (independentProductTrajectory_measurable S R))
  have hY : Measurable Y := measurable_snd.comp ((measurable_pi_apply n).comp (independentProductTrajectory_measurable S R))
  have hm := independentProductSourceProcess_coordinate_laws S R n
  rw [← hm.1,← hm.2]
  let μ := Measure.map X P
  let ν := Measure.map Y P
  let C := {x | ProSto.Appendices.sourceProbabilityMass μ x ≥ ProSto.Appendices.sourceProbabilityMass ν x}
  have hC : MeasurableSet C := (Set.to_countable C).measurableSet
  have hatt := ProSto.Appendices.sourceTotalVariation_attained μ ν
  change ProSto.Appendices.sourceTotalVariation μ ν ≤ _
  rw [hatt]
  change |(μ C).toReal-(ν C).toReal|≤_
  rw [show μ C=P (X ⁻¹' C) from Measure.map_apply hX hC,
    show ν C=P (Y ⁻¹' C) from Measure.map_apply hY hC]
  let A : Set (Ω×Ω') := {ω | independentMeetingTime S R ω≤(n : WithTop ℕ)}
  have ht := independentMeetingTime_isStoppingTime S R hK
  have hA : MeasurableSet A := ht.measurableSpace_le _ (ht.measurableSet_le' n)
  have heX : (X ⁻¹' C)∩A={ω | independentMeetingTime S R ω≤(n : WithTop ℕ) ∧
      (independentProductTrajectory S R ω n).1∈C} := by ext ω; simp [X,A,and_comm]
  have heY : (Y ⁻¹' C)∩A={ω | independentMeetingTime S R ω≤(n : WithTop ℕ) ∧
      (independentProductTrajectory S R ω n).2∈C} := by ext ω; simp [Y,A,and_comm]
  have hcancel : P ((X ⁻¹' C)∩A)=P ((Y ⁻¹' C)∩A) := by
    rw [heX,heY]
    exact independentMeeting_post_contributions_equal S R hK n C hC
  have hAc : Aᶜ={ω | (n : WithTop ℕ)< independentMeetingTime S R ω} := by ext ω; simp [A,not_le]
  simpa only [hAc] using coupling_probability_set_difference_bound P (X ⁻¹' C) (Y ⁻¹' C) A hA hcancel

/-- Actual TV convergence follows once finite meeting has been derived from
original product recurrence; this stage does not assume a TV limit. -/
theorem independentMeeting_totalVariation_tendsto_zero
    (S : SourceMarkovProcess Ω E) (R : SourceMarkovProcess Ω' E) (hK : R.transition=S.transition)
    (hpos : ∀ x y, ∃ r : ℕ, ∀ n, r≤n → 0<countableKernelPower S.transition n x y)
    (μ : Measure E) (hprob : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight S.transition (fun x => μ {x})) (z : E) :
    Tendsto (fun n => ProSto.Appendices.sourceTotalVariation
      (Measure.map (fun ω => S.trajectory ω n) S.measure)
      (Measure.map (fun ω => R.trajectory ω n) R.measure)) atTop (𝓝 0) := by
  letI := S.probability
  letI := R.probability
  have hfinite := independentMeetingTime_finite_ae S R hK hpos μ hprob hInv z
  have htail := coupling_stoppingTime_survival_tendsto_zero (S.measure.prod R.measure)
    (sourceMarkovProcessFiltration (independentProductSourceProcess S R hK)) (independentMeetingTime S R)
    (independentMeetingTime_isStoppingTime S R hK) hfinite
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
  · exact Filter.Eventually.of_forall fun n => by
      rw [ProSto.Appendices.sourceTotalVariation_attained]
      exact abs_nonneg _
  · exact Filter.Eventually.of_forall (independentMeeting_totalVariation_bound S R hK)

end ProSto.Markov
