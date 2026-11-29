import ProSto.Brownian.WienerIntegralCompactModification
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The source's uniform-Cauchy extraction, in the compact continuous-path
Banach space. Doob gives L² convergence of actual step paths; its subsequence
converges almost surely in the compact sup norm. The extraction theorem uses
the Markov/Borel–Cantelli alternative explicitly allowed in the printed proof. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hBm : ∀ t,Measurable (B t))

theorem sourceWienerCompactIntegral_step_tendsto (T : ℝ≥0) (f : SourceWienerHilbert)
    (a : ℕ → SourceWienerStepCoefficients)
    (ha : Tendsto (fun n => sourceWienerStepIntegrand (a n)) atTop (𝓝 f)) :
    Tendsto (fun n => sourceWienerCompactStepLp P B hB hBm T (a n)) atTop
      (𝓝 (sourceWienerCompactIntegral P B hB hBm T f)) := by
  have h := (sourceWienerCompactIntegral P B hB hBm T).continuous.continuousAt.tendsto.comp ha
  simpa only [Function.comp_def,sourceWienerCompactIntegral_step] using h

theorem sourceWiener_actual_uniform_step_limit (T : ℝ≥0) (f : SourceWienerHilbert) :
    ∃ a : ℕ → SourceWienerStepCoefficients,
      Tendsto (fun n => sourceWienerStepIntegrand (a n)) atTop (𝓝 f) ∧
      ∃ ns : ℕ → ℕ,StrictMono ns ∧
        ∀ᵐ ω ∂P,Tendsto (fun n => sourceWienerCompactStep P B hB hBm T (a (ns n)) ω) atTop
          (𝓝 (sourceWienerCompactModification P B hB hBm f T ω)) := by
  obtain ⟨a,ha⟩ := sourceWienerStep_approximation_exists f
  have ht := sourceWienerCompactIntegral_step_tendsto P B hB hBm T f a ha
  obtain ⟨ns,hns,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  refine ⟨a,ha,ns,hns,?_⟩
  have he := ae_all_iff.mpr (fun n => (sourceWienerCompactStep_memLp P B hB hBm T (a n)).coeFn_toLp)
  filter_upwards [he,hlim] with ω he hlim
  change Tendsto (fun n => sourceWienerCompactStepLp P B hB hBm T (a (ns n)) ω) atTop
    (𝓝 (sourceWienerCompactModification P B hB hBm f T ω)) at hlim
  have heq : (fun n => sourceWienerCompactStepLp P B hB hBm T (a (ns n)) ω) =
      (fun n => sourceWienerCompactStep P B hB hBm T (a (ns n)) ω) := funext (fun n => he (ns n))
  rw [heq] at hlim
  exact hlim

end ProSto.Brownian
