import ProSto.Brownian.BrownianRawNondegenerateBoundary
import ProSto.Brownian.BmStrongMarkovAECompanion
import ProSto.Brownian.EnglishBrownianNaturalZeroStartCompanion

/-! Isolated D14 source resolution. The stopping time is finite on a
nonempty measurable null component. The Brownian model has everywhere
continuous paths, so the conditioning defect is independent of D07. The conditional measure is explicitly normalized
restriction; no claim is made about every arbitrary choice of regular
conditional law on an event of probability zero. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian.EnglishNullStop
abbrev Sample := RawNondegenerateBoundary.Sample
abbrev P := RawNondegenerateBoundary.P
abbrev F := RawNondegenerateBoundary.F
abbrev B := RawNondegenerateBoundary.B (∅ : Set ℝ≥0)

def stop : Sample → ℝ≥0∞ := Sum.elim (fun _ => ∞) (fun _ => 0)
def finiteEvent : Set Sample := {ω | stop ω<∞}

theorem stop_isStoppingTime : IsStoppingTime F stop := by
  intro t
  have hm : Measurable[F t] stop := measurable_const.sumElim measurable_const
  change MeasurableSet[F t] {ω | stop ω≤(t : ℝ≥0∞)}
  exact measurableSet_le hm measurable_const

theorem finiteEvent_eq : finiteEvent=Set.range (Sum.inr : ℝ≥0 → Sample) := by
  ext ω
  cases ω <;> simp [finiteEvent,stop]

theorem finiteEvent_measurable : MeasurableSet finiteEvent := by
  rw [finiteEvent_eq]
  exact measurableSet_range_inr

theorem finiteEvent_nonempty : finiteEvent.Nonempty := ⟨Sum.inr 0,by simp [finiteEvent,stop]⟩

theorem finiteEvent_null : P finiteEvent=0 := by
  change (sourceWienerMeasure 1).map Sum.inl finiteEvent=0
  rw [Measure.map_apply measurable_inl finiteEvent_measurable]
  simp [finiteEvent,stop]

theorem source_isBrownian : IsSourceFilteredBrownian 1 P F B := RawNondegenerateBoundary.B_isBrownian ∅

theorem continuous_everywhere (ω : Sample) : Continuous (fun t => B t ω) := by
  cases ω with
  | inl w => exact w.continuous
  | inr x =>
    have he : (fun t => B t (Sum.inr x))=(fun _ => (0 : Fin 1 → ℝ)) := by
      funext t i
      simp [B,RawNondegenerateBoundary.B,brownianNullComponentProcess,RawNondegenerateBoundary.spike,
        RawStoppingBoundary.process]
    rw [he]
    exact continuous_const

theorem conditional_measure_zero : ProbabilityTheory.cond P finiteEvent=0 := by
  have hr : P.restrict finiteEvent=0 := Measure.restrict_eq_zero.mpr finiteEvent_null
  simp [ProbabilityTheory.cond,hr]

theorem conditional_not_probability : ¬IsProbabilityMeasure (ProbabilityTheory.cond P finiteEvent) := by
  intro h
  let _ := h
  have he : ProbabilityTheory.cond P finiteEvent Set.univ=1 := measure_univ
  simp [conditional_measure_zero] at he

theorem conditional_coordinate_law_failure :
    ¬HasLaw (fun ω => sourceBrownianStoppedShift B stop ω 1 0) (gaussianReal 0 1)
      (ProbabilityTheory.cond P finiteEvent) := by
  intro h
  have he := congrArg (fun μ : Measure ℝ => μ Set.univ) h.map_eq
  simp [conditional_measure_zero] at he

theorem conditional_path_law_failure :
    ¬HasLaw (sourceBrownianStoppedShift B stop) (P.map (fun ω t => B t ω))
      (ProbabilityTheory.cond P finiteEvent) := by
  have hm : Measurable (fun ω t => B t ω) :=
    Measurable.of_eval (fun t => (source_isBrownian.adapted t).mono (F.le t) le_rfl)
  let _ : IsProbabilityMeasure (P.map (fun ω t => B t ω)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  intro h
  have he := congrArg (fun μ : Measure (ℝ≥0 → Fin 1 → ℝ) => μ Set.univ) h.map_eq
  simp [conditional_measure_zero] at he

theorem source_counterexample :
    IsSourceFilteredBrownian 1 P F B ∧ IsFrenchSourceBrownian 1 P B ∧
    (∀ ω, Continuous (fun t => B t ω)) ∧ IsStoppingTime F stop ∧
    finiteEvent.Nonempty ∧ MeasurableSet finiteEvent ∧ P finiteEvent=0 ∧
    ProbabilityTheory.cond P finiteEvent=0 ∧
    ¬HasLaw (sourceBrownianStoppedShift B stop) (P.map (fun ω t => B t ω))
      (ProbabilityTheory.cond P finiteEvent) ∧
    ¬HasLaw (fun ω => sourceBrownianStoppedShift B stop ω 1 0) (gaussianReal 0 1)
      (ProbabilityTheory.cond P finiteEvent) :=
  ⟨source_isBrownian,source_isBrownian.isFrenchSourceBrownian,continuous_everywhere,
    stop_isStoppingTime,finiteEvent_nonempty,finiteEvent_measurable,finiteEvent_null,
    conditional_measure_zero,conditional_path_law_failure,conditional_coordinate_law_failure⟩
end ProSto.Brownian.EnglishNullStop
