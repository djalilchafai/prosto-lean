import ProSto.Brownian.EnglishBrownianBareStrongMarkovStoppedLaws
import ProSto.Brownian.EnglishBrownianInitialDefinitions

/-! Actual stopped increment variance and dependence on the stopping past.
Both are computed from primitive constructed laws, without a desired
post-stopping-law or failure hypothesis. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

theorem englishBareSpikedStoppedIncrement_memLp :
    MemLp (englishBareSpikedStoppedIncrement 1) 2 englishBrownianSpikeLaw := by
  have hG := englishBareOriginalStoppedIncrement_one_law.hasGaussianLaw.memLp_two
  have hA := englishBareStrongAmplitude_law.hasGaussianLaw.memLp_two
  have he : englishBareSpikedStoppedIncrement 1=
      englishBareOriginalStoppedIncrement 1-englishBareStrongAmplitude := by
    funext ω
    exact englishBareSpikedStoppedIncrement_formula 1 (by norm_num) ω
  rw [he]
  exact hG.sub hA

theorem englishBareSpikedStoppedIncrement_covariance :
    covariance (englishBareSpikedStoppedIncrement 1) englishBareStrongAmplitude englishBrownianSpikeLaw = -1 := by
  have hG := englishBareOriginalStoppedIncrement_one_law.hasGaussianLaw.memLp_two
  have hA := englishBareStrongAmplitude_law.hasGaussianLaw.memLp_two
  have he : englishBareSpikedStoppedIncrement 1=
      englishBareOriginalStoppedIncrement 1-englishBareStrongAmplitude := by
    funext ω
    exact englishBareSpikedStoppedIncrement_formula 1 (by norm_num) ω
  rw [he,covariance_sub_left hG hA hA,
    englishBareOriginalStoppedIncrement_independent_amplitude.covariance_eq_zero hG hA,
    covariance_self hA.aemeasurable,englishBareStrongAmplitude_law.variance_eq,variance_id_gaussianReal]
  norm_num

theorem englishBareSpikedStoppedIncrement_variance :
    variance (englishBareSpikedStoppedIncrement 1) englishBrownianSpikeLaw = 2 := by
  have hG := englishBareOriginalStoppedIncrement_one_law.hasGaussianLaw.memLp_two
  have hA := englishBareStrongAmplitude_law.hasGaussianLaw.memLp_two
  have he : englishBareSpikedStoppedIncrement 1=
      englishBareOriginalStoppedIncrement 1-englishBareStrongAmplitude := by
    funext ω
    exact englishBareSpikedStoppedIncrement_formula 1 (by norm_num) ω
  rw [he,variance_sub hG hA,
    englishBareOriginalStoppedIncrement_independent_amplitude.covariance_eq_zero hG hA,
    englishBareOriginalStoppedIncrement_one_law.variance_eq,
    englishBareStrongAmplitude_law.variance_eq,variance_id_gaussianReal]
  norm_num

theorem englishBareSpikedStoppedIncrement_not_standard_gaussian :
    ¬ HasLaw (englishBareSpikedStoppedIncrement 1) (gaussianReal 0 1) englishBrownianSpikeLaw := by
  intro h
  have hv := h.variance_eq
  rw [englishBareSpikedStoppedIncrement_variance,variance_id_gaussianReal] at hv
  norm_num at hv

theorem englishBareStrongSpiked_shift_not_independent_stopping_past :
    ¬ Indep (MeasurableSpace.comap
      (sourceBrownianStoppedShift englishBareStrongSpiked englishBareStrongStop) inferInstance)
      (sourcePoissonStoppingSigma englishBrownianSpikeFiltration englishBareStrongStop
        englishBareStrongStop_isStoppingTime) englishBrownianSpikeLaw := by
  intro h
  have hA : Measurable[sourcePoissonStoppingSigma englishBrownianSpikeFiltration englishBareStrongStop
      englishBareStrongStop_isStoppingTime] englishBareStrongAmplitude :=
    (measurable_pi_apply (0 : Fin 1)).comp englishBareStrongStop_time_one_measurable
  have hI : IndepFun (sourceBrownianStoppedShift englishBareStrongSpiked englishBareStrongStop)
      englishBareStrongAmplitude englishBrownianSpikeLaw :=
    (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_right h hA.comap_le)
  have hi : IndepFun (englishBareSpikedStoppedIncrement 1) englishBareStrongAmplitude englishBrownianSpikeLaw :=
    hI.comp ((measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply (1 : ℝ≥0))) measurable_id
  have hc := hi.covariance_eq_zero englishBareSpikedStoppedIncrement_memLp
    englishBareStrongAmplitude_law.hasGaussianLaw.memLp_two
  rw [englishBareSpikedStoppedIncrement_covariance] at hc
  norm_num at hc

theorem englishBareStrongSpiked_shift_not_ordinary :
    ¬ IsEnglishSourceBrownian 1 englishBrownianSpikeLaw
      (fun u ω => sourceBrownianStoppedShift englishBareStrongSpiked englishBareStrongStop ω u) := by
  intro h
  have hl := h.increment_law 0 1 (by norm_num)
  have he : HasLaw (fun x : Fin 1 → ℝ => x 0) (gaussianReal 0 1) (sourceBrownianGaussian 1 1) :=
    (measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 1) 0).hasLaw
  have hh := he.comp (show HasLaw (fun ω =>
      sourceBrownianStoppedShift englishBareStrongSpiked englishBareStrongStop ω 1)
      (sourceBrownianGaussian 1 1) englishBrownianSpikeLaw by
    simpa only [tsub_zero,sourceBrownianStoppedShift,sourceBrownianStoppedValue,sub_self,sub_zero] using hl)
  exact englishBareSpikedStoppedIncrement_not_standard_gaussian hh

theorem englishBareStrongSpiked_stopped_path_law_failure :
    ¬ HasLaw (sourceBrownianStoppedShift englishBareStrongSpiked englishBareStrongStop)
      (englishBrownianSpikeLaw.map (fun ω t => englishBareStrongSpiked t ω)) englishBrownianSpikeLaw := by
  intro h
  let φ : (ℝ≥0 → Fin 1 → ℝ) → ℝ := fun p => p 1 0
  have hφ : Measurable φ := (measurable_pi_apply (0 : Fin 1)).comp (measurable_pi_apply (1 : ℝ≥0))
  have hpath : Measurable (fun ω t => englishBareStrongSpiked t ω) :=
    Measurable.of_eval fun t => (englishBareStrongSpiked_adapted t).mono
      (englishBrownianSpikeFiltration.le t) le_rfl
  have hscalar : HasLaw (fun ω => englishBareStrongSpiked 1 ω 0) (gaussianReal 0 1)
      englishBrownianSpikeLaw := by
    apply englishBareStrongAmplitude_law.congr
    filter_upwards [englishBareStrongSpiked_fixed_time_ae 1] with ω hω
    rw [hω]
    rfl
  have he : HasLaw φ (gaussianReal 0 1)
      (englishBrownianSpikeLaw.map (fun ω t => englishBareStrongSpiked t ω)) := by
    refine ⟨hφ.aemeasurable,?_⟩
    rw [Measure.map_map hφ hpath]
    exact hscalar.map_eq
  exact englishBareSpikedStoppedIncrement_not_standard_gaussian (he.comp h)

theorem englishBareStrongStop_not_ae_bounded :
    ¬ ∃ R : ℝ≥0, ∀ᵐ ω ∂englishBrownianSpikeLaw, englishBareStrongStop ω≤(R : ℝ≥0∞) := by
  rintro ⟨R,hR⟩
  have hUpper : ∀ᵐ ω ∂englishBrownianSpikeLaw, englishBareStrongAmplitude ω≤(R : ℝ) := by
    filter_upwards [hR] with ω hω
    have hclock : englishBrownianSpikeClock ω≤R := ENNReal.coe_le_coe.mp hω
    have hreal := NNReal.coe_le_coe.mpr hclock
    change (1 : ℝ)+Real.exp (englishBareStrongAmplitude ω)≤(R : ℝ) at hreal
    linarith [Real.add_one_le_exp (englishBareStrongAmplitude ω)]
  have hGauss : ∀ᵐ x ∂gaussianReal 0 1, x≤(R : ℝ) :=
    (englishBareStrongAmplitude_law.ae_iff (p := fun x => x≤(R : ℝ)) (by measurability)).mp hUpper
  have hvol : ∀ᵐ x : ℝ ∂volume, x≤(R : ℝ) :=
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0)≠0)).ae_le hGauss
  have hzero := ae_iff.mp hvol
  simp only [not_le] at hzero
  change (volume : Measure ℝ) (Ioi (R : ℝ))=0 at hzero
  have hm : (volume : Measure ℝ) (Icc ((R : ℝ)+1) ((R : ℝ)+2))≤volume (Ioi (R : ℝ)) := by
    apply measure_mono
    intro x hx
    exact lt_of_lt_of_le (by linarith : (R : ℝ)<(R : ℝ)+1) hx.1
  rw [hzero,Real.volume_Icc] at hm
  have he : ((R : ℝ)+2)-((R : ℝ)+1)=1 := by ring
  rw [he] at hm
  norm_num at hm

end ProSto.Brownian
