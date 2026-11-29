import ProSto.Markov.CanonicalGeometricVisitLaw
import ProSto.Markov.CanonicalInitialRestrictionAndPowers
import Mathlib.Probability.ConditionalProbability

/-! Full positive-integer geometric return-count statement on the original
probability space, ch-markov.tex:825–828. No target law or Markov interface is
assumed: the conditioned trajectory law is derived from primitive source data. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- The course's conditioning on the initial state, on the original space. -/
def sourceInitialCondition (S : SourceMarkovProcess Ω E) (x : E) : Measure Ω :=
  S.measure[| {ω | S.trajectory ω 0 = x}]

/-- The actual positive-return probability under the initial-state conditioning. -/
def sourceConditionalReturnProbability (S : SourceMarkovProcess Ω E) (x : E) : ℝ≥0∞ :=
  sourceInitialCondition S x {ω | ∃ n : ℕ, 0 < n ∧ S.trajectory ω n = x}

/-- Conditioning an arbitrary primitive source chain at a positive initial
atom yields the genuine canonical trajectory law from that state. -/
theorem sourceInitialCondition_trajectory_law
    (S : SourceMarkovProcess Ω E) (x : E) (hx : 0 < S.initialLaw x) :
    (sourceInitialCondition S x).map S.trajectory =
      (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure := by
  let I : Set (ℕ → E) := {ω | ω 0 = x}
  have hI : MeasurableSet I := (measurableSet_singleton x).preimage (measurable_pi_apply 0)
  have hLaw : S.measure.map S.trajectory =
      (canonicalSourceLaw S.initialLaw S.initialLaw_sum S.transition S.transition_row_sum x).measure :=
    sourceMarkovProcess_map_eq_canonical S x
  have hRestrict : (S.measure.restrict {ω | S.trajectory ω 0 = x}).map S.trajectory =
      S.initialLaw x • (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure := by
    calc
      _ = (S.measure.map S.trajectory).restrict I := (Measure.restrict_map S.measurable_trajectory hI).symm
      _ = _ := by
        rw [hLaw]
        exact canonicalSourceLaw_restrict_initial
          S.initialLaw S.initialLaw_sum S.transition S.transition_row_sum x x
  have hfinite : S.initialLaw x ≠ ∞ := by
    rw [← S.initial_atom x]
    letI := S.probability
    exact measure_ne_top _ _
  unfold sourceInitialCondition ProbabilityTheory.cond
  rw [Measure.map_smul _ S.measurable_trajectory.aemeasurable, hRestrict,
    S.initial_atom x, smul_smul, ENNReal.inv_mul_cancel (ne_of_gt hx) hfinite, one_smul]

/-- The conditional return probability uses the same actual first positive
return event as the canonical source definition. -/
theorem sourceConditionalReturnProbability_eq_canonical
    (S : SourceMarkovProcess Ω E) (x : E) (hx : 0 < S.initialLaw x) :
    sourceConditionalReturnProbability S x =
      canonicalReturnProbability S.transition S.transition_row_sum x x := by
  have hm := firstHitAtYEvent_measurable (actualFirstReturn (E := E)) x
    actualFirstReturn_isFirstHitFamily
  rw [actualFirstHitEvent_eq_positiveVisit] at hm
  have h := congrArg (fun P : Measure (ℕ → E) =>
      P {ω | ∃ n : ℕ, 0 < n ∧ ω n = x}) (sourceInitialCondition_trajectory_law S x hx)
  rw [Measure.map_apply S.measurable_trajectory hm] at h
  change sourceConditionalReturnProbability S x = _ at h
  rw [h]
  unfold canonicalReturnProbability returnProbability
  rw [actualFirstHitEvent_eq_positiveVisit]

/-- Literal source law, AE finiteness, and reciprocal/Green mean for the actual
visit count, conditioned on the original initial event. The success parameter
is the positive escape probability, and the geometric law is shifted by one. -/
theorem geometric_visits_full_source
    (S : SourceMarkovProcess Ω E) (x : E) (hx : 0 < S.initialLaw x)
    (hρ : sourceConditionalReturnProbability S x < 1) :
    (sourceInitialCondition S x).map (fun ω => pathVisitCount x (S.trajectory ω)) =
      (geometricMeasure (sourceEscapeParameter (sourceConditionalReturnProbability S x))).map
        (fun n : ℕ => ((n+1 : ℕ) : ℝ≥0∞)) ∧
    (∀ᵐ ω ∂sourceInitialCondition S x, pathVisitCount x (S.trajectory ω) ≠ ∞) ∧
    (∫⁻ ω, pathVisitCount x (S.trajectory ω) ∂sourceInitialCondition S x) =
      kernelGreenPotential S.transition x x ∧
    kernelGreenPotential S.transition x x = (1-sourceConditionalReturnProbability S x)⁻¹ := by
  have hr := sourceConditionalReturnProbability_eq_canonical S x hx
  have hc : canonicalReturnProbability S.transition S.transition_row_sum x x < 1 := by
    rwa [← hr]
  have hl := sourceInitialCondition_trajectory_law S x hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (sourceInitialCondition S x).map (pathVisitCount x ∘ S.trajectory) = _
    rw [← Measure.map_map (pathVisitCount_measurable x) S.measurable_trajectory, hl, hr]
    exact canonical_totalVisits_geometric_law S.transition S.transition_row_sum x hc
  · apply ae_of_ae_map (μ := sourceInitialCondition S x)
      (p := fun ω => pathVisitCount x ω ≠ ∞) S.measurable_trajectory.aemeasurable
    rw [hl]
    filter_upwards [canonical_afterZero_finite_ae S.transition S.transition_row_sum x hc] with ω hω
    exact fun h => hω ((pathInfiniteVisits_iff_afterZero_count_eq_top x ω).mp h)
  · have h := lintegral_map (μ := sourceInitialCondition S x)
      (pathVisitCount_measurable x) S.measurable_trajectory
    rw [hl] at h
    rw [← h]
    exact (canonical_totalVisits_mean S.transition S.transition_row_sum x hc).1
  · rw [hr]
    exact (canonical_totalVisits_mean S.transition S.transition_row_sum x hc).2

/-- Transience also makes the displayed mean genuinely finite; no moment
hypothesis is added to the source chain. -/
theorem geometric_visits_mean_finite
    (S : SourceMarkovProcess Ω E) (x : E) (hx : 0 < S.initialLaw x)
    (hρ : sourceConditionalReturnProbability S x < 1) :
    (∫⁻ ω, pathVisitCount x (S.trajectory ω) ∂sourceInitialCondition S x) < ∞ := by
  have h := geometric_visits_full_source S x hx hρ
  rw [h.2.2.1, h.2.2.2]
  exact lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr hρ)))

end ProSto.Markov
