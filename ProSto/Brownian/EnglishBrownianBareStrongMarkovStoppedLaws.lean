import ProSto.Brownian.EnglishBrownianBareStrongMarkovModel

/-! Actual unbounded stopping laws of the underlying continuous Wiener
process, then the exact stopped increment of the bare random-amplitude
modification. The desired failure is not an input. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

def englishBareStrongAmplitude (ω : EnglishBrownianSpikeSample) : ℝ :=
  brownianSourceVectorModel 1 1 ω 0

def englishBareOriginalStoppedIncrement (u : ℝ≥0) (ω : EnglishBrownianSpikeSample) : ℝ :=
  sourceBrownianStoppedShift (brownianSourceVectorModel 1) englishBareStrongStop ω u 0

def englishBareSpikedStoppedIncrement (u : ℝ≥0) (ω : EnglishBrownianSpikeSample) : ℝ :=
  sourceBrownianStoppedShift englishBareStrongSpiked englishBareStrongStop ω u 0

theorem englishBareStrongAmplitude_law :
    HasLaw englishBareStrongAmplitude (gaussianReal 0 1) englishBrownianSpikeLaw :=
  brownianSourceScalarModel_time_one_law.comp
    (measurePreserving_eval (fun _ : Fin 1 => preBrownianNormalProduct) 0).hasLaw

theorem englishBareOriginalStoppedShift_law :
    HasLaw (sourceBrownianStoppedShift (brownianSourceVectorModel 1) englishBareStrongStop)
      (englishBrownianSpikeLaw.map (fun ω t => brownianSourceVectorModel 1 t ω)) englishBrownianSpikeLaw := by
  have h := bm_strong_markov_ae_companion 1 englishBrownianSpikeLaw englishBrownianSpikeFiltration
    (brownianSourceVectorModel 1) (brownian_source_vector_model 1) englishBareStrongStop
    englishBareStrongStop_isStoppingTime (by rw [englishBareStrongStop_finite_event];simp)
  have hL := h.2.2.2.1
  simpa only [englishBareStrongStop_finite_event,ProbabilityTheory.cond,Measure.restrict_univ,
    measure_univ,inv_one,one_smul] using hL

theorem englishBareOriginalStoppedShift_independent :
    Indep (MeasurableSpace.comap
      (sourceBrownianStoppedShift (brownianSourceVectorModel 1) englishBareStrongStop) inferInstance)
      (sourcePoissonStoppingSigma englishBrownianSpikeFiltration englishBareStrongStop
        englishBareStrongStop_isStoppingTime) englishBrownianSpikeLaw := by
  have h := bm_strong_markov_ae_companion 1 englishBrownianSpikeLaw englishBrownianSpikeFiltration
    (brownianSourceVectorModel 1) (brownian_source_vector_model 1) englishBareStrongStop
    englishBareStrongStop_isStoppingTime (by rw [englishBareStrongStop_finite_event];simp)
  have hI := h.2.2.2.2.1
  simpa only [englishBareStrongStop_finite_event,ProbabilityTheory.cond,Measure.restrict_univ,
    measure_univ,inv_one,one_smul] using hI

theorem englishBareOriginalStoppedIncrement_one_law :
    HasLaw (englishBareOriginalStoppedIncrement 1) (gaussianReal 0 1) englishBrownianSpikeLaw := by
  let φ : (ℝ≥0 → Fin 1 → ℝ) → ℝ := fun p => p 1 0
  have hφ : Measurable φ := (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply (1 : ℝ≥0))
  have hpath : Measurable (fun ω t => brownianSourceVectorModel 1 t ω) :=
    Measurable.of_eval fun t => brownianSourceVectorModel_measurable 1 t
  have he : HasLaw φ (gaussianReal 0 1)
      (englishBrownianSpikeLaw.map (fun ω t => brownianSourceVectorModel 1 t ω)) := by
    refine ⟨hφ.aemeasurable,?_⟩
    rw [Measure.map_map hφ hpath]
    exact englishBareStrongAmplitude_law.map_eq
  exact he.comp englishBareOriginalStoppedShift_law

theorem englishBareOriginalStoppedIncrement_independent_amplitude :
    IndepFun (englishBareOriginalStoppedIncrement 1) englishBareStrongAmplitude englishBrownianSpikeLaw := by
  have hA : Measurable[sourcePoissonStoppingSigma englishBrownianSpikeFiltration englishBareStrongStop
      englishBareStrongStop_isStoppingTime] englishBareStrongAmplitude :=
    (measurable_pi_apply (0 : Fin 1)).comp englishBareStrongStop_time_one_measurable
  have hi : IndepFun (sourceBrownianStoppedShift (brownianSourceVectorModel 1) englishBareStrongStop)
      englishBareStrongAmplitude englishBrownianSpikeLaw :=
    (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_right englishBareOriginalStoppedShift_independent hA.comap_le)
  exact hi.comp ((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply (1 : ℝ≥0))) measurable_id

theorem englishBareSpikedStoppedIncrement_formula (u : ℝ≥0) (hu : 0<u) (ω : EnglishBrownianSpikeSample) :
    englishBareSpikedStoppedIncrement u ω=englishBareOriginalStoppedIncrement u ω-englishBareStrongAmplitude ω := by
  simp only [englishBareSpikedStoppedIncrement,englishBareOriginalStoppedIncrement,
    sourceBrownianStoppedShift,sourceBrownianStoppedValue,sourceBrownianStoppedFuture,
    englishBareStrongStop,ENNReal.coe_ne_top,↓reduceIte,ENNReal.toNNReal_coe,add_zero]
  rw [englishBareStrongSpiked_after_clock ω u hu,englishBareStrongSpiked_at_clock]
  simp only [Pi.sub_apply,Pi.add_apply,englishBareStrongAmplitude]
  ring

theorem englishBareStrongSpiked_stopped_shift_formula (u : ℝ≥0) (hu : 0<u)
    (ω : EnglishBrownianSpikeSample) :
    sourceBrownianStoppedShift englishBareStrongSpiked englishBareStrongStop ω u=
      sourceBrownianStoppedShift (brownianSourceVectorModel 1) englishBareStrongStop ω u-
        brownianSourceVectorModel 1 1 ω := by
  simp only [sourceBrownianStoppedShift,sourceBrownianStoppedValue,sourceBrownianStoppedFuture,
    englishBareStrongStop,ENNReal.coe_ne_top,↓reduceIte,ENNReal.toNNReal_coe,add_zero]
  rw [englishBareStrongSpiked_after_clock ω u hu,englishBareStrongSpiked_at_clock]
  abel

theorem englishBareStrongSpiked_stopped_shift_aemeasurable :
    AEMeasurable (sourceBrownianStoppedShift englishBareStrongSpiked englishBareStrongStop)
      englishBrownianSpikeLaw := by
  let g : ((ℝ≥0 → Fin 1 → ℝ) × (Fin 1 → ℝ)) → ℝ≥0 → Fin 1 → ℝ :=
    fun p u => if u=0 then 0 else p.1 u-p.2
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro u
    dsimp only [g]
    split_ifs <;> fun_prop

  have hm := hg.comp_aemeasurable
    (englishBareOriginalStoppedShift_law.aemeasurable.prodMk
      (brownianSourceVectorModel_measurable 1 1).aemeasurable)
  have he : g ∘ (fun ω =>
      (sourceBrownianStoppedShift (brownianSourceVectorModel 1) englishBareStrongStop ω,
        brownianSourceVectorModel 1 1 ω)) =
      sourceBrownianStoppedShift englishBareStrongSpiked englishBareStrongStop := by
    funext ω u
    by_cases hu : u=0
    · simp [g,hu,sourceBrownianStoppedShift,sourceBrownianStoppedValue]
    · simpa only [Function.comp_apply,g,hu,↓reduceIte] using
        (englishBareStrongSpiked_stopped_shift_formula u (pos_iff_ne_zero.mpr hu) ω).symm
  rw [he] at hm
  exact hm

end ProSto.Brownian
