import ProSto.Martingales.MandelbrotCascadeArchivedTailSource
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Original exam2025:524–527: convergence in probability and the printed
expectation of an event, explicitly normalized as the expectation of its
indicator. This continuation preserves the accepted all-threshold proof. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Martingales

theorem mandelbrotCascadeLimit_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hsecond : (∫⁻ ω, ENNReal.ofReal ((W [false] ω)^2) ∂P) < 2) (root : ℝ) :
    TendstoInMeasure P (mandelbrotCascadeTotalEnergy W root) atTop
      (mandelbrotCascadeLimit W root) := by
  apply tendstoInMeasure_of_tendsto_ae
    (fun k => ((mandelbrotCascadeTotalEnergy_adapted W hm root k).mono
      ((mandelbrotCascadeFiltration W hm).le k) le_rfl).aestronglyMeasurable)
  exact (mandelbrotCascadeLimit_L2_properties P W hm hi heq hmean hsecond root).2.1

theorem mandelbrotCascadeLimit_tendstoInMeasure_via_L2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hsecond : (∫⁻ ω, ENNReal.ofReal ((W [false] ω)^2) ∂P) < 2) (root : ℝ) :
    TendstoInMeasure P (mandelbrotCascadeTotalEnergy W root) atTop
      (mandelbrotCascadeLimit W root) := by
  exact tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞)≠0)
    (mandelbrotCascadeLimit_L2_convergence P W hm hi heq hmean hsecond root).1

theorem mandelbrotCascade_event_expectation_normalization
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (root ε : ℝ) (k : ℕ) :
    Integrable ({ω | ε < mandelbrotCascadeTotalEnergy W root k ω}.indicator
      (fun _ : Ω => (1:ℝ))) P ∧
    (∫ ω, {ω | ε < mandelbrotCascadeTotalEnergy W root k ω}.indicator
      (fun _ : Ω => (1:ℝ)) ω ∂P) = P.real {ω | ε < mandelbrotCascadeTotalEnergy W root k ω} := by
  have hs : MeasurableSet {ω | ε < mandelbrotCascadeTotalEnergy W root k ω} :=
    measurableSet_lt measurable_const ((mandelbrotCascadeTotalEnergy_adapted W hm root k).mono
      ((mandelbrotCascadeFiltration W hm).le k) le_rfl)
  exact ⟨(integrable_const (1:ℝ)).indicator hs,integral_indicator_one hs⟩

theorem mandelbrotCascade_archived_probability_expressions_source
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : List Bool → Ω → ℝ) (hm : ∀ v, Measurable (W v)) (hi : iIndepFun W P)
    (heq : ∀ v w, IdentDistrib (W v) (W w) P P)
    (hmean : ∀ v, (∫ ω, W v ω ∂P) = 1)
    (hsecond : (∫⁻ ω, ENNReal.ofReal ((W [false] ω)^2) ∂P) < 2)
    (hpositive : ∀ᵐ ω ∂P, 0 < W [false] ω)
    (hnc : ¬ (W [false] =ᵐ[P] fun _ => 1)) (root : ℝ) (hroot : 0 < root) :
    TendstoInMeasure P (mandelbrotCascadeTotalEnergy W root) atTop (mandelbrotCascadeLimit W root) ∧
    (∀ ε : ℝ, 0 < ε →
      (∀ k : ℕ, Integrable ({ω | ε < mandelbrotCascadeTotalEnergy W root k ω}.indicator
        (fun _ : Ω => (1:ℝ))) P ∧
        (∫ ω, {ω | ε < mandelbrotCascadeTotalEnergy W root k ω}.indicator
          (fun _ : Ω => (1:ℝ)) ω ∂P) = P.real {ω | ε < mandelbrotCascadeTotalEnergy W root k ω}) ∧
      Integrable ({ω | ε < mandelbrotCascadeLimit W root ω}.indicator (fun _ : Ω => (1:ℝ))) P ∧
      (∫ ω, {ω | ε < mandelbrotCascadeLimit W root ω}.indicator (fun _ : Ω => (1:ℝ)) ω ∂P) =
        P.real {ω | ε < mandelbrotCascadeLimit W root ω} ∧
      Tendsto (fun k => ∫ ω, {ω | ε < mandelbrotCascadeTotalEnergy W root k ω}.indicator
        (fun _ : Ω => (1:ℝ)) ω ∂P) atTop
        (𝓝 (P.real {ω | ε < mandelbrotCascadeLimit W root ω}))) := by
  refine ⟨mandelbrotCascadeLimit_tendstoInMeasure P W hm hi heq hmean hsecond root,fun ε hε => ?_⟩
  have hs : MeasurableSet {ω | ε < mandelbrotCascadeLimit W root ω} :=
    measurableSet_lt measurable_const (mandelbrotCascadeLimit_measurable W hm root)
  refine ⟨fun k => mandelbrotCascade_event_expectation_normalization P W hm root ε k,
    (integrable_const (1:ℝ)).indicator hs,integral_indicator_one hs,?_⟩
  have ht := (mandelbrotCascade_archived_tail_source P W hm hi heq hmean hsecond hpositive hnc root hroot).2 ε hε
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top P {ω | ε < mandelbrotCascadeLimit W root ω})).comp ht
  have hk (k : ℕ) : (∫ ω, {ω | ε < mandelbrotCascadeTotalEnergy W root k ω}.indicator
      (fun _ : Ω => (1:ℝ)) ω ∂P)=P.real {ω | ε < mandelbrotCascadeTotalEnergy W root k ω} :=
    (mandelbrotCascade_event_expectation_normalization P W hm root ε k).2
  simp_rw [hk]
  exact hreal

end ProSto.Martingales
