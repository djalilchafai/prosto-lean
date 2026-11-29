import ProSto.Brownian.EnglishBrownianContinuitySpikeModel
import ProSto.Brownian.BmStrongMarkovAECompanion

/-! An actual everywhere-finite stopping time known from the time1 value
of the constructed source Wiener process. No bound or integrable-time
hypothesis is imposed. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

def englishBareStrongStop (ω : EnglishBrownianSpikeSample) : ℝ≥0∞ :=
  englishBrownianSpikeClock ω

theorem englishBareStrongStop_finite (ω : EnglishBrownianSpikeSample) :
    englishBareStrongStop ω<∞ := ENNReal.coe_lt_top

theorem englishBareStrongStop_toNNReal (ω : EnglishBrownianSpikeSample) :
    (englishBareStrongStop ω).toNNReal=englishBrownianSpikeClock ω := ENNReal.toNNReal_coe _

theorem englishBareStrongStop_gt_one (ω : EnglishBrownianSpikeSample) :
    (1 : ℝ≥0∞)<englishBareStrongStop ω := by
  exact ENNReal.coe_lt_coe.mpr (englishBrownianSpikeClock_gt_one ω)

theorem englishBareStrongStop_isStoppingTime :
    IsStoppingTime englishBrownianSpikeFiltration englishBareStrongStop := by
  intro t
  change MeasurableSet[englishBrownianSpikeFiltration t]
    {ω | englishBareStrongStop ω≤(t : ℝ≥0∞)}
  by_cases ht : t<1
  · have he : {ω | englishBareStrongStop ω≤(t : ℝ≥0∞)}=∅ := by
      ext ω
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      intro h
      have h' : englishBrownianSpikeClock ω≤t := ENNReal.coe_le_coe.mp h
      exact not_le_of_gt (englishBrownianSpikeClock_gt_one ω) (h'.trans ht.le)
    rw [he]
    exact @MeasurableSet.empty EnglishBrownianSpikeSample (englishBrownianSpikeFiltration t)
  · have hW1 : Measurable[englishBrownianSpikeFiltration t] (brownianSourceVectorModel 1 1) :=
      ((brownian_source_vector_model 1).adapted 1).mono
        (englishBrownianSpikeFiltration.mono (le_of_not_gt ht)) le_rfl
    have hM : Measurable[englishBrownianSpikeFiltration t]
        (fun ω => (1 : ℝ)+Real.exp (brownianSourceVectorModel 1 1 ω 0)) :=
      measurable_const.add (((measurable_pi_apply (0 : Fin 1)).comp hW1).exp)
    have he : {ω | englishBareStrongStop ω≤(t : ℝ≥0∞)}=
        {ω | (1 : ℝ)+Real.exp (brownianSourceVectorModel 1 1 ω 0)≤(t : ℝ)} := by
      ext ω
      simp only [englishBareStrongStop,ENNReal.coe_le_coe,mem_ofPred_eq]
      rfl
    rw [he]
    exact measurableSet_le hM measurable_const

theorem englishBareStrongStop_finite_event :
    {ω | englishBareStrongStop ω<∞}=univ := by
  ext ω
  simp [englishBareStrongStop_finite]

open ProSto.Poisson

theorem englishBareStrongStop_time_one_le_stoppingSigma :
    englishBrownianSpikeFiltration 1 ≤ sourcePoissonStoppingSigma englishBrownianSpikeFiltration
      englishBareStrongStop englishBareStrongStop_isStoppingTime := by
  intro E hE
  refine ⟨englishBrownianSpikeFiltration.le 1 E hE,fun t => ?_⟩
  by_cases ht : t<1
  · have he : {ω | englishBareStrongStop ω≤(t : ℝ≥0∞)}=∅ := by
      ext ω
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      intro h
      have h' : englishBrownianSpikeClock ω≤t := ENNReal.coe_le_coe.mp h
      exact not_le_of_gt (englishBrownianSpikeClock_gt_one ω) (h'.trans ht.le)
    rw [he,inter_empty]
    exact @MeasurableSet.empty EnglishBrownianSpikeSample (englishBrownianSpikeFiltration t)
  · exact (englishBrownianSpikeFiltration.mono (le_of_not_gt ht) E hE).inter
      (englishBareStrongStop_isStoppingTime t)

theorem englishBareStrongStop_time_one_measurable :
    Measurable[sourcePoissonStoppingSigma englishBrownianSpikeFiltration
      englishBareStrongStop englishBareStrongStop_isStoppingTime] (brownianSourceVectorModel 1 1) :=
  ((brownian_source_vector_model 1).adapted 1).mono englishBareStrongStop_time_one_le_stoppingSigma le_rfl

end ProSto.Brownian
