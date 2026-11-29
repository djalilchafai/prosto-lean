import ProSto.Brownian.BrownianNullComponent
import ProSto.Brownian.BrownianRawStoppingMeasurabilityBoundary

/-! A genuine one-dimensional Brownian counterexample to the literal raw
stopped-coordinate measurability assertion: an actual canonical Brownian
space is augmented by a Borel null component, with measurable diagonal
spikes there. The actual stopped future at time one reveals a non-Borel set.
No Brownian model is assumed; the constructed canonical one is used. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian.RawNondegenerateBoundary

abbrev Sample := SourceWienerPath 1 ⊕ ℝ≥0
def P : Measure Sample := brownianNullComponentMeasure (sourceWienerMeasure 1)
instance : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (brownianNullComponentMeasure _))
def F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Sample) :=
  brownianNullComponentFiltration (sourceWienerFiltration 1)

def spike (H : Set ℝ≥0) (t x : ℝ≥0) : Fin 1 → ℝ :=
  fun _ => RawStoppingBoundary.process H t (Sum.inr x)

theorem spike_measurable (H : Set ℝ≥0) (t : ℝ≥0) : Measurable (spike H t) := by
  have h : Measurable (fun x : ℝ≥0 => RawStoppingBoundary.process H t (Sum.inr x)) :=
    (RawStoppingBoundary.process_adapted H t).comp measurable_inr
  exact Measurable.of_eval (fun _ => h)

def B (H : Set ℝ≥0) : ℝ≥0 → Sample → Fin 1 → ℝ :=
  brownianNullComponentProcess (sourceWienerEvaluation 1) (spike H)

theorem B_isBrownian (H : Set ℝ≥0) : IsSourceFilteredBrownian 1 P F (B H) :=
  brownianNullComponent_isBrownian (sourceWienerMeasure 1) (sourceWienerFiltration 1)
    (sourceWienerEvaluation 1) (sourceWiener_canonical_Brownian 1)
    (fun w => w.continuous) (spike H) (spike_measurable H)

def stop : Sample → ℝ≥0∞ := Sum.elim (fun _ => 0) (fun x => (x : ℝ≥0∞))

theorem stop_isStoppingTime : IsStoppingTime F stop := by
  intro t
  have hm : Measurable[F t] stop := measurable_const.sumElim measurable_coe_nnreal_ennreal
  change MeasurableSet[F t] {ω | stop ω ≤ (t : ℝ≥0∞)}
  exact measurableSet_le hm measurable_const

theorem stop_finite (ω : Sample) : stop ω<∞ := by
  cases ω <;> simp [stop]

theorem stop_finite_probability : P {ω | stop ω<∞}=1 := by
  have he : {ω : Sample | stop ω<∞}=Set.univ := by ext ω; simp [stop_finite]
  rw [he,measure_univ]

theorem stopped_value_nonmeasurable (H : Set ℝ≥0) (hH : ¬MeasurableSet H) :
    ¬Measurable (fun z => sourceBrownianStoppedValue (B H) stop z 0) := by
  intro hm
  have hr := hm.comp (measurable_inr : Measurable (Sum.inr : ℝ≥0 → Sample))
  have he : (fun x : ℝ≥0 => sourceBrownianStoppedValue (B H) stop (Sum.inr x) 0) ⁻¹' {1}=H := by
    ext x
    by_cases hx : x∈H <;>
      simp [sourceBrownianStoppedValue,sourceBrownianStoppedFuture,stop,B,brownianNullComponentProcess,
        spike,RawStoppingBoundary.process,hx]
  exact hH (he ▸ (measurableSet_singleton (1 : ℝ)).preimage hr)

theorem stopped_shift_nonmeasurable (H : Set ℝ≥0) (hH : ¬MeasurableSet H) :
    ¬Measurable (fun z => sourceBrownianStoppedShift (B H) stop z 1 0) := by
  intro hm
  have hr := hm.comp (measurable_inr : Measurable (Sum.inr : ℝ≥0 → Sample))
  have he : (fun x : ℝ≥0 => sourceBrownianStoppedShift (B H) stop (Sum.inr x) 1 0) ⁻¹' {-1}=H := by
    ext x
    have hneq : x≠x+1 := ne_of_lt (lt_add_of_pos_right x zero_lt_one)
    by_cases hx : x∈H <;>
      simp [sourceBrownianStoppedShift,sourceBrownianStoppedValue,sourceBrownianStoppedFuture,stop,B,
        brownianNullComponentProcess,spike,RawStoppingBoundary.process,hx,hneq]
  exact hH (he ▸ (measurableSet_singleton (-1 : ℝ)).preimage hr)

theorem stopped_shift_vector_nonmeasurable (H : Set ℝ≥0) (hH : ¬MeasurableSet H) :
    ¬Measurable (fun z => sourceBrownianStoppedShift (B H) stop z 1) := by
  intro hm
  exact stopped_shift_nonmeasurable H hH ((measurable_pi_apply 0).comp hm)

theorem actual_Brownian_raw_strong_Markov_boundary :
    ∃ H : Set ℝ≥0, IsSourceFilteredBrownian 1 P F (B H) ∧ IsStoppingTime F stop ∧
      (∀ ω, stop ω<∞) ∧ P {ω | stop ω<∞}=1 ∧
      ¬Measurable (fun z => sourceBrownianStoppedValue (B H) stop z 0) ∧
      ¬Measurable (fun z => sourceBrownianStoppedShift (B H) stop z 1 0) ∧
      ¬Measurable (fun z => sourceBrownianStoppedShift (B H) stop z 1) := by
  obtain ⟨H,hH⟩ := RawStoppingBoundary.exists_nonmeasurable_nnreal
  exact ⟨H,B_isBrownian H,stop_isStoppingTime,stop_finite,stop_finite_probability,
    stopped_value_nonmeasurable H hH,stopped_shift_nonmeasurable H hH,
    stopped_shift_vector_nonmeasurable H hH⟩

end ProSto.Brownian.RawNondegenerateBoundary
