import ProSto.Basics.StableDomainOfAttractionRescaledJumpMeasures
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Explicit candidate Lévy jump measures for the corrected stable
companion, with arbitrary asymmetric weights. They are measures defined
from power-law densities; no stable law or limiting process is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableLevyPositiveDensity (α c x : ℝ) : ℝ≥0∞ :=
  if 0 < x then ENNReal.ofReal (α*c*x^(-(α+1))) else 0

theorem stableLevyPositiveDensity_measurable (α c : ℝ) :
    Measurable (stableLevyPositiveDensity α c) := by
  unfold stableLevyPositiveDensity
  apply Measurable.ite measurableSet_Ioi _ measurable_const
  fun_prop

def stableLevyPositiveMeasure (α c : ℝ) : Measure ℝ :=
  volume.withDensity (stableLevyPositiveDensity α c)

def stableLevyJumpMeasure (α p : ℝ) : Measure ℝ :=
  stableLevyPositiveMeasure α p +
    (stableLevyPositiveMeasure α (1-p)).map (fun x : ℝ => -x)

theorem stableLevyPositiveMeasure_singleton (α c x : ℝ) :
    stableLevyPositiveMeasure α c {x} = 0 := by
  apply (withDensity_absolutelyContinuous volume (stableLevyPositiveDensity α c))
  exact measure_singleton x

theorem stableLevy_positive_power_tail_integral (α c r : ℝ)
    (hα : 0 < α) (hc : 0 ≤ c) (hr : 0 < r) :
    (∫⁻ x in Ioi r, ENNReal.ofReal (α*c*x^(-(α+1))) ∂volume) =
      ENNReal.ofReal (c*r^(-α)) := by
  have hi : IntegrableOn (fun x : ℝ => α*c*x^(-(α+1))) (Ioi r) volume :=
    (integrableOn_Ioi_rpow_of_lt (show -(α+1) < -1 by linarith) hr).const_mul _
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi r)] (fun x : ℝ => α*c*x^(-(α+1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change r < x at hx
    have hx0 : 0 < x := hr.trans hx
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn,integral_const_mul,
    integral_Ioi_rpow_of_lt (show -(α+1) < -1 by linarith) hr,
    show -(α+1)+1 = -α by ring]
  congr 1
  field_simp
  <;> ring

theorem stableLevyPositiveMeasure_tail (α c r : ℝ)
    (hα : 0 < α) (hc : 0 ≤ c) (hr : 0 < r) :
    stableLevyPositiveMeasure α c (Ioi r) = ENNReal.ofReal (c*r^(-α)) := by
  rw [stableLevyPositiveMeasure,withDensity_apply _ measurableSet_Ioi]
  calc
    _ = ∫⁻ x in Ioi r, ENNReal.ofReal (α*c*x^(-(α+1))) ∂volume := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change r < x at hx
      simp only [stableLevyPositiveDensity,ite_eq_left (hr.trans hx)]
    _ = _ := stableLevy_positive_power_tail_integral α c r hα hc hr

end ProSto.Basics
