import ProSto.Basics.StableLevyExponentLaw
import ProSto.Basics.StableLevyContinuousCharacteristicKernel

/-! The actual exponent law with continuous compensation is a derived
finite translation of the law constructed from finite jump measures. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableLevyContinuousExponentLaw (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbabilityMeasure ℝ :=
  (stableLevyExponentLaw α p hα hα2 hp0 hp1).map (· + stableLevyCompensationDrift α p)

theorem stableLevyContinuousExponentLaw_characteristic (α p t : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    charFun (stableLevyContinuousExponentLaw α p hα hα2 hp0 hp1 : Measure ℝ) t =
      Complex.exp (stableLevyContinuousCharacteristicExponent α p t) := by
  change charFun ((stableLevyExponentLaw α p hα hα2 hp0 hp1 : Measure ℝ).map
    (· + stableLevyCompensationDrift α p)) t = _
  rw [charFun_map_add_const,stableLevyExponentLaw_characteristic α p t hα hα2 hp0 hp1,
    ← Complex.exp_add,stableLevyContinuousCharacteristicExponent_compensation α p t hα hα2 hp0 hp1]
  congr 1
  simp only [Real.inner_apply,starRingEnd_apply,star_trivial]
  push_cast
  ring

end ProSto.Basics
