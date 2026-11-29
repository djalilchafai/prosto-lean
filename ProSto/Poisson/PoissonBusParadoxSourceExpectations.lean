import ProSto.Poisson.PoissonBusParadoxOriginalMeanLimits
import ProSto.Poisson.PoissonBusParadoxResidualIid

/-! Literal strict-tail layer cake and the inspection-footnote equality of
means, with genuine integrability on the original probability space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonBus_backward_strict_layercake
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ ω, poissonBusBackward t (fun i => E i ω) ∂P)=
      ∫ u in Ioc 0 t, P.real {ω | u < poissonBusBackward t (fun i => E i ω)} := by
  have hi := poissonBus_backward_integrable P E hE rate hr hlaw hind t ht
  have hg := poissonBus_bounds_ae P E rate hr hlaw hind t ht
  rw [hi.integral_eq_integral_Ioc_meas_le (hg.mono fun _ h => h.1) (hg.mono fun _ h => h.2.1)]
  apply integral_congr_ae
  filter_upwards [meas_le_ae_eq_meas_lt P (volume.restrict (Ioc 0 t))
    (fun ω => poissonBusBackward t (fun i => E i ω))] with u hu
  exact congrArg ENNReal.toReal hu

theorem poissonBus_original_ratio_formula
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ ω, poissonBusIntervalLength t (fun i => E i ω) ∂P)/(1/rate)=2-Real.exp (-rate*t) := by
  rw [poissonBus_original_mean_eq P E hE rate hr hlaw hind t ht]
  exact poissonBus_mean_ratio rate t hr

theorem poissonBus_bulb_remaining_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (t : ℝ≥0) :
    (∫ ω, poissonBusForward t (fun i => E i ω) ∂P)=∫ ω, E 0 ω ∂P := by
  rw [poissonBus_forward_mean P E hE rate hr hlaw hind t]
  exact ((hlaw 0).integral_eq.trans (integral_id_expMeasure hr)).symm

theorem poissonBus_fixed_interval_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (n : ℕ) :
    Integrable (fun ω => sourcePoissonArrival (fun i => E i ω) (n+1)-
      sourcePoissonArrival (fun i => E i ω) n) P ∧
      (∫ ω, sourcePoissonArrival (fun i => E i ω) (n+1)-
        sourcePoissonArrival (fun i => E i ω) n ∂P)=1/rate := by
  have hh := poissonBus_fixed_interval_hasLaw P E rate hlaw n
  exact ⟨hh.integrable (integrable_id_expMeasure hr),hh.integral_eq.trans (integral_id_expMeasure hr)⟩

end ProSto.Poisson
