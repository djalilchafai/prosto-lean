import ProSto.Basics.StableLevyStableLaw
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Actual time-indexed probability laws and their convolution semigroup,
derived from the constructed stable law. This stage does not yet construct
a càdlàg process or claim trajectory convergence. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_scaled_law_characteristic (α p c t : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc : 0 < c) :
    let ν : Measure ℝ := stableLevyContinuousExponentLaw α p hα hα2 hp0 hp1
    charFun (ν.map (fun x => c*x+stableLevyScalingDrift α p c)) t =
      Complex.exp (((c^α : ℝ) : ℂ)*stableLevyContinuousCharacteristicExponent α p t) := by
  intro ν
  have he : ν.map (fun x => c*x+stableLevyScalingDrift α p c) =
      (ν.map (fun x => c*x)).map (· + stableLevyScalingDrift α p c) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [he,charFun_map_add_const,charFun_map_mul,
    stableLevyContinuousExponentLaw_characteristic α p (c*t) hα hα2 hp0 hp1,← Complex.exp_add]
  congr 1
  have hh := stableLevy_exponent_scaling α p c t hα hα2 hp0 hp1 hc
  simp only [Real.inner_apply,starRingEnd_apply,star_trivial]
  push_cast
  convert hh.symm using 1 <;> ring

def stableLevyProcessMarginal (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ≥0) : Measure ℝ :=
  if t = 0 then Measure.dirac 0 else
    (stableLevyContinuousExponentLaw α p hα hα2 hp0 hp1 : Measure ℝ).map
      (fun x => ((t : ℝ)^(1/α))*x+stableLevyScalingDrift α p ((t : ℝ)^(1/α)))

instance stableLevyProcessMarginal_probability (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ≥0) :
    IsProbabilityMeasure (stableLevyProcessMarginal α p hα hα2 hp0 hp1 t) := by
  by_cases ht : t = 0 <;> simp only [stableLevyProcessMarginal,ht,ite_true,ite_false] <;> infer_instance

def stableLevyProcessMarginalProbability (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨stableLevyProcessMarginal α p hα hα2 hp0 hp1 t,inferInstance⟩

theorem stableLevyProcessMarginal_zero (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    stableLevyProcessMarginal α p hα hα2 hp0 hp1 0 = Measure.dirac 0 := by
  simp only [stableLevyProcessMarginal,ite_true]

theorem stableLevyProcessMarginal_characteristic (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ≥0) (t : ℝ) :
    charFun (stableLevyProcessMarginal α p hα hα2 hp0 hp1 s) t =
      Complex.exp (((s : ℝ) : ℂ)*stableLevyContinuousCharacteristicExponent α p t) := by
  by_cases hs : s = 0
  · subst s
    rw [stableLevyProcessMarginal_zero]
    simp
  · have hs0 : 0 < (s : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hs)
    rw [stableLevyProcessMarginal,ite_eq_right hs,
      stableLevy_scaled_law_characteristic α p _ t hα hα2 hp0 hp1 (rpow_pos_of_pos hs0 _)]
    rw [one_div]
    congr 1
    congr 1
    exact congrArg Complex.ofReal (Real.rpow_inv_rpow s.prop hα.ne')

theorem stableLevyProcessMarginal_add (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s t : ℝ≥0) :
    ((stableLevyProcessMarginal α p hα hα2 hp0 hp1 s).prod
      (stableLevyProcessMarginal α p hα hα2 hp0 hp1 t)).map (fun z => z.1+z.2) =
        stableLevyProcessMarginal α p hα hα2 hp0 hp1 (s+t) := by
  apply Measure.ext_of_charFun
  funext θ
  rw [charFun_map_add_prod_eq_mul]
  simp only [Pi.mul_apply]
  rw [
    stableLevyProcessMarginal_characteristic α p hα hα2 hp0 hp1 s θ,
    stableLevyProcessMarginal_characteristic α p hα hα2 hp0 hp1 t θ,
    stableLevyProcessMarginal_characteristic α p hα hα2 hp0 hp1 (s+t) θ,← Complex.exp_add]
  congr 1
  push_cast
  ring

end ProSto.Basics
