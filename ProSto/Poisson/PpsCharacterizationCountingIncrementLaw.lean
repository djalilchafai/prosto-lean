import ProSto.Poisson.PoissonCountMarginalFromArrivals
import ProSto.Poisson.PpsWeakMarkovFullSourceTheorem

/-! Source `pps-carac` (i) ⇒ (ii), one actual increment. The accepted
weak shifted-path law and Gamma-derived marginal law give the Poisson law
at the interval length, including zero-length intervals. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem pps_counting_increment_poisson_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (s t : ℝ≥0) (hst : s ≤ t) :
    HasLaw (fun ω => sourcePoissonIidPath E ω t - sourcePoissonIidPath E ω s)
      (poissonMeasure (Real.toNNReal (rate*((t : ℝ)-(s : ℝ))))) P := by
  let d : ℝ≥0 := t-s
  let r : ℝ≥0 := ⟨rate*(d : ℝ), mul_nonneg hr.le d.prop⟩
  let : IsProbabilityMeasure (sourcePoissonWaitLaw rate) := sourcePoissonWaitLaw_isProbability rate hr
  have hcanonical : HasLaw (fun w : ℕ → ℝ => sourcePoissonPath w d) (poissonMeasure r)
      (sourcePoissonWaitLaw rate) :=
    sourcePoisson_count_has_poisson_law (sourcePoissonWaitLaw rate) (fun i w => w i)
      (fun i => measurable_pi_apply i) rate hr (sourcePoissonWaitLaw_coordinate_law rate hr)
      (sourcePoissonWaitLaw_independent rate hr) d d.prop
  have hEval : HasLaw (fun p : ℝ≥0 → ℕ => p d) (poissonMeasure r) (sourcePoissonProcessLaw rate) := by
    refine ⟨(measurable_pi_apply d).aemeasurable, ?_⟩
    change ((sourcePoissonWaitLaw rate).map sourcePoissonPath).map (fun p : ℝ≥0 → ℕ => p d) = _
    rw [Measure.map_map (measurable_pi_apply d) measurable_sourcePoissonPath]
    exact hcanonical.map_eq
  have h := hEval.fun_comp (sourcePoisson_iid_shifted_law P E hE rate hr hlaw hind s)
  have he : (fun ω => sourcePoissonIidShift E s ω d) =
      (fun ω => sourcePoissonIidPath E ω t - sourcePoissonIidPath E ω s) := by
    funext ω
    unfold sourcePoissonIidShift sourcePoissonShiftedPath sourcePoissonIidPath sourcePoissonPath
    rw [← NNReal.coe_add, show s+d=t by dsimp [d]; exact add_tsub_cancel_of_le hst]
  have hrEq : r = Real.toNNReal (rate*((t : ℝ)-(s : ℝ))) := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (mul_nonneg hr.le (sub_nonneg.mpr (by exact_mod_cast hst)))]
    change rate * ((t-s : ℝ≥0) : ℝ) = _
    rw [NNReal.coe_sub hst]
  simpa only [Function.comp_def, he, hrEq] using h

end ProSto.Poisson
