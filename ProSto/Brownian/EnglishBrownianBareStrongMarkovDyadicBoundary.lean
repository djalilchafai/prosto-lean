import ProSto.Brownian.EnglishBrownianBareStrongMarkovStoppedLaws

/-! The literal strict dyadic ceilings from the printed proof miss the
actual spike. The proposed path limits at the stopping value and in the
shifted process are genuinely false, not merely unproved without continuity. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

theorem englishBareStrongSpiked_upper_future_eq (n : ℕ) (ω : EnglishBrownianSpikeSample) (u : ℝ≥0) :
    sourceBrownianStoppedFuture englishBareStrongSpiked (poissonStoppingDyadic englishBareStrongStop n) ω u=
      sourceBrownianStoppedFuture (brownianSourceVectorModel 1) (poissonStoppingDyadic englishBareStrongStop n) ω u := by
  have hgt := poissonDyadicUpper_gt n (englishBrownianSpikeClock ω)
  have hb : poissonDyadicUpper n (englishBrownianSpikeClock ω)+u≠englishBrownianSpikeClock ω :=
    ne_of_gt (hgt.trans_le (le_add_of_nonneg_right (show (0 : ℝ≥0)≤u from zero_le)))
  simp only [sourceBrownianStoppedFuture,poissonStoppingDyadic,englishBareStrongStop,
    ENNReal.coe_ne_top,↓reduceIte,ENNReal.toNNReal_coe]
  simp only [englishBareStrongSpiked,hb,↓reduceIte,add_zero]

theorem englishBareStrongSpiked_upper_shift_eq (n : ℕ) (ω : EnglishBrownianSpikeSample) (u : ℝ≥0) :
    sourceBrownianStoppedShift englishBareStrongSpiked (poissonStoppingDyadic englishBareStrongStop n) ω u=
      sourceBrownianStoppedShift (brownianSourceVectorModel 1) (poissonStoppingDyadic englishBareStrongStop n) ω u := by
  simp only [sourceBrownianStoppedShift,sourceBrownianStoppedValue,englishBareStrongSpiked_upper_future_eq]

theorem englishBareStrongAmplitude_nonzero_ae :
    ∀ᵐ ω ∂englishBrownianSpikeLaw, englishBareStrongAmplitude ω≠0 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  apply (englishBareStrongAmplitude_law.ae_iff (p := fun x : ℝ => x≠0) (by measurability)).mpr
  exact ae_iff.mpr (by simp)

theorem englishBareStrongSpiked_dyadic_shift_limit_actual (ω : EnglishBrownianSpikeSample) (u : ℝ≥0) :
    Tendsto (fun n => sourceBrownianStoppedShift englishBareStrongSpiked
      (poissonStoppingDyadic englishBareStrongStop n) ω u) atTop
      (𝓝 (sourceBrownianStoppedShift (brownianSourceVectorModel 1) englishBareStrongStop ω u)) := by
  simpa only [englishBareStrongSpiked_upper_shift_eq] using
    sourceBrownianStoppedShift_dyadic_tendsto (brownianSourceVectorModel 1) englishBareStrongStop ω
      (brownianSourceVectorModel_continuous 1 ω) u

theorem englishBareStrongSpiked_dyadic_shift_source_limit_false :
    ∀ᵐ ω ∂englishBrownianSpikeLaw,
      ¬ Tendsto (fun n => sourceBrownianStoppedShift englishBareStrongSpiked
        (poissonStoppingDyadic englishBareStrongStop n) ω 1) atTop
        (𝓝 (sourceBrownianStoppedShift englishBareStrongSpiked englishBareStrongStop ω 1)) := by
  filter_upwards [englishBareStrongAmplitude_nonzero_ae] with ω hA
  intro hlim
  have he := tendsto_nhds_unique (englishBareStrongSpiked_dyadic_shift_limit_actual ω 1) hlim
  have he0 := congrFun he 0
  change englishBareOriginalStoppedIncrement 1 ω=englishBareSpikedStoppedIncrement 1 ω at he0
  rw [englishBareSpikedStoppedIncrement_formula 1 (by norm_num) ω] at he0
  apply hA
  linarith

theorem englishBareStrongSpiked_dyadic_value_source_limit_false :
    ∀ᵐ ω ∂englishBrownianSpikeLaw,
      ¬ Tendsto (fun n => sourceBrownianStoppedValue englishBareStrongSpiked
        (poissonStoppingDyadic englishBareStrongStop n) ω) atTop
        (𝓝 (sourceBrownianStoppedValue englishBareStrongSpiked englishBareStrongStop ω)) := by
  filter_upwards [englishBareStrongAmplitude_nonzero_ae] with ω hA
  intro hlim
  have hW := sourceBrownianStoppedFuture_dyadic_tendsto (brownianSourceVectorModel 1)
    englishBareStrongStop ω (brownianSourceVectorModel_continuous 1 ω) 0
  have hlim' : Tendsto (fun n => sourceBrownianStoppedValue englishBareStrongSpiked
      (poissonStoppingDyadic englishBareStrongStop n) ω) atTop
      (𝓝 (sourceBrownianStoppedValue (brownianSourceVectorModel 1) englishBareStrongStop ω)) := by
    simpa only [sourceBrownianStoppedValue,englishBareStrongSpiked_upper_future_eq] using hW
  have he := congrFun (tendsto_nhds_unique hlim' hlim) 0
  simp only [sourceBrownianStoppedValue,sourceBrownianStoppedFuture,englishBareStrongStop,
    ENNReal.coe_ne_top,↓reduceIte,ENNReal.toNNReal_coe,add_zero] at he
  rw [englishBareStrongSpiked_at_clock] at he
  simp only [Pi.add_apply] at he
  apply hA
  change brownianSourceVectorModel 1 1 ω 0=0
  linarith

theorem englishBareStrongSpiked_not_continuous_ae :
    ∀ᵐ ω ∂englishBrownianSpikeLaw, ¬ Continuous (fun t => englishBareStrongSpiked t ω) := by
  filter_upwards [englishBareStrongSpiked_dyadic_value_source_limit_false] with ω hω
  intro hc
  exact hω (sourceBrownianStoppedFuture_dyadic_tendsto englishBareStrongSpiked englishBareStrongStop ω hc 0)

theorem englishBareStrongSpiked_not_ae_continuous :
    ¬ (∀ᵐ ω ∂englishBrownianSpikeLaw, Continuous (fun t => englishBareStrongSpiked t ω)) := by
  intro hc
  obtain ⟨ω,hω,hcω⟩ := (englishBareStrongSpiked_not_continuous_ae.and hc).exists
  exact hω hcω

end ProSto.Brownian
