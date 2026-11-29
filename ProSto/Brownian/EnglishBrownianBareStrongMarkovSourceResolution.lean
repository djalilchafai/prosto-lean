import ProSto.Brownian.EnglishBrownianBareStrongMarkovFailure
import ProSto.Brownian.EnglishBrownianBareStrongMarkovDyadicBoundary
import ProSto.Brownian.EnglishBrownianBareStrongMarkovContinuityCompanion

/-! D07atomic3/4, English983–996/1007–1046 versus French999–1012/1023–1064.
The bare filtered-clause interpretation has an actual unbounded finite
stopping-time counterexample, including wrong shifted law and dependence on
the stopping past. The printed strict-dyadic path limits actually fail.
The inherited-continuity interpretation is not declared false: the labelled
companion retains the full accepted unbounded/possibly-infinite conditional
AE strong-Markov law and independence. Raw stopped-time measurability on
incomplete spaces and conditioning on a null finite-stop event remain the
separate source-domain issues; no completion convention is silently imposed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

theorem englishBareStrongStop_conditioning_eq :
    ProbabilityTheory.cond englishBrownianSpikeLaw {ω | englishBareStrongStop ω<∞}=englishBrownianSpikeLaw := by
  simp only [englishBareStrongStop_finite_event,ProbabilityTheory.cond,Measure.restrict_univ,
    measure_univ,inv_one,one_smul]

theorem englishFiltered_bare_strong_markov_source_counterexample :
    IsProbabilityMeasure englishBrownianSpikeLaw ∧
    IsEnglishFilteredBrownianBare 1 englishBrownianSpikeLaw englishBrownianSpikeFiltration englishBareStrongSpiked ∧
    IsStoppingTime englishBrownianSpikeFiltration englishBareStrongStop ∧
    (∀ ω, englishBareStrongStop ω<∞) ∧
    englishBrownianSpikeLaw {ω | englishBareStrongStop ω<∞}=1 ∧
    (¬ ∃ R : ℝ≥0, ∀ᵐ ω ∂englishBrownianSpikeLaw, englishBareStrongStop ω≤(R : ℝ≥0∞)) ∧
    AEMeasurable (sourceBrownianStoppedShift englishBareStrongSpiked englishBareStrongStop) englishBrownianSpikeLaw ∧
    (¬ HasLaw (sourceBrownianStoppedShift englishBareStrongSpiked englishBareStrongStop)
      (englishBrownianSpikeLaw.map (fun ω t => englishBareStrongSpiked t ω))
      (ProbabilityTheory.cond englishBrownianSpikeLaw {ω | englishBareStrongStop ω<∞})) ∧
    (¬ Indep (MeasurableSpace.comap
      (sourceBrownianStoppedShift englishBareStrongSpiked englishBareStrongStop) inferInstance)
      (sourcePoissonStoppingSigma englishBrownianSpikeFiltration englishBareStrongStop
        englishBareStrongStop_isStoppingTime)
      (ProbabilityTheory.cond englishBrownianSpikeLaw {ω | englishBareStrongStop ω<∞})) ∧
    (¬ IsEnglishSourceBrownian 1 englishBrownianSpikeLaw
      (fun u ω => sourceBrownianStoppedShift englishBareStrongSpiked englishBareStrongStop ω u)) := by
  rw [englishBareStrongStop_conditioning_eq]
  exact ⟨inferInstance,englishBareStrongSpiked_bare_filtered,englishBareStrongStop_isStoppingTime,
    englishBareStrongStop_finite,by rw [englishBareStrongStop_finite_event,measure_univ],
    englishBareStrongStop_not_ae_bounded,englishBareStrongSpiked_stopped_shift_aemeasurable,
    englishBareStrongSpiked_stopped_path_law_failure,englishBareStrongSpiked_shift_not_independent_stopping_past,
    englishBareStrongSpiked_shift_not_ordinary⟩

theorem englishFiltered_bare_strong_markov_proof_scope_counterexample :
    IsEnglishFilteredBrownianBare 1 englishBrownianSpikeLaw englishBrownianSpikeFiltration englishBareStrongSpiked ∧
    sourceBrownianConditionalFourierCondition englishBrownianSpikeLaw englishBrownianSpikeFiltration englishBareStrongSpiked ∧
    (∀ freq, Martingale (sourceBrownianFourierExponential englishBareStrongSpiked freq)
      englishBrownianSpikeFiltration englishBrownianSpikeLaw) ∧
    (∀ freq, Martingale (sourceBrownianLaplaceExponential englishBareStrongSpiked freq)
      englishBrownianSpikeFiltration englishBrownianSpikeLaw) ∧
    IsStoppingTime englishBrownianSpikeFiltration englishBareStrongStop ∧
    (∀ ω, englishBareStrongStop ω<∞) ∧
    (∀ᵐ ω ∂englishBrownianSpikeLaw,
      ¬ Tendsto (fun n => sourceBrownianStoppedValue englishBareStrongSpiked
        (poissonStoppingDyadic englishBareStrongStop n) ω) atTop
        (𝓝 (sourceBrownianStoppedValue englishBareStrongSpiked englishBareStrongStop ω))) ∧
    (∀ᵐ ω ∂englishBrownianSpikeLaw,
      ¬ Tendsto (fun n => sourceBrownianStoppedShift englishBareStrongSpiked
        (poissonStoppingDyadic englishBareStrongStop n) ω 1) atTop
        (𝓝 (sourceBrownianStoppedShift englishBareStrongSpiked englishBareStrongStop ω 1))) :=
  ⟨englishBareStrongSpiked_bare_filtered,englishBareStrongSpiked_conditional_fourier,
    englishBareStrongSpiked_fourier_martingale,englishBareStrongSpiked_laplace_martingale,
    englishBareStrongStop_isStoppingTime,englishBareStrongStop_finite,
    englishBareStrongSpiked_dyadic_value_source_limit_false,englishBareStrongSpiked_dyadic_shift_source_limit_false⟩

end ProSto.Brownian
