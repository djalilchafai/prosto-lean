import ProSto.Basics.StableLevyScalingDrift
import ProSto.Basics.StableLevyContinuousExponentLaw
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Genuine alpha-stability of the constructed law: arbitrary positive
weighted independent copies equal an affine image of that same law.
The scaling drift is an actual finite integral, including alpha one. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableLevyStableScale (α a b : ℝ) : ℝ := (a^α+b^α)^(1/α)
def stableLevyStableShift (α p a b : ℝ) : ℝ :=
  stableLevyScalingDrift α p (stableLevyStableScale α a b)-
    stableLevyScalingDrift α p a-stableLevyScalingDrift α p b

theorem stableLevyStableScale_pos (α a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < stableLevyStableScale α a b :=
  rpow_pos_of_pos (add_pos (rpow_pos_of_pos ha _) (rpow_pos_of_pos hb _)) _

theorem stableLevyStableScale_power (α a b : ℝ) (hα : 0 < α) (ha : 0 < a) (hb : 0 < b) :
    (stableLevyStableScale α a b)^α = a^α+b^α := by
  unfold stableLevyStableScale
  rw [one_div,Real.rpow_inv_rpow (add_nonneg (rpow_pos_of_pos ha _).le
    (rpow_pos_of_pos hb _).le) hα.ne']

theorem stableLevy_weighted_copies_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ) (α p a b : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha : 0 < a) (hb : 0 < b)
    (hX : HasLaw X (stableLevyContinuousExponentLaw α p hα hα2 hp0 hp1 : Measure ℝ) P)
    (hY : HasLaw Y (stableLevyContinuousExponentLaw α p hα hα2 hp0 hp1 : Measure ℝ) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω => a*X ω+b*Y ω)
      ((stableLevyContinuousExponentLaw α p hα hα2 hp0 hp1 : Measure ℝ).map
        (fun z => stableLevyStableScale α a b*z+stableLevyStableShift α p a b)) P := by
  refine ⟨(hX.aemeasurable.const_mul a).add (hY.aemeasurable.const_mul b),?_⟩
  apply Measure.ext_of_charFun
  funext t
  let c := stableLevyStableScale α a b
  let d := stableLevyStableShift α p a b
  let ν : Measure ℝ := stableLevyContinuousExponentLaw α p hα hα2 hp0 hp1
  have hind : IndepFun (fun ω => a*X ω) (fun ω => b*Y ω) P :=
    hXY.comp (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)
  rw [congrFun (hind.charFun_map_fun_add_eq_mul (hX.aemeasurable.const_mul a)
    (hY.aemeasurable.const_mul b)) t]
  simp only [Pi.mul_apply]
  rw [charFun_map_mul_comp hX.aemeasurable,charFun_map_mul_comp hY.aemeasurable,hX.map_eq,hY.map_eq]
  have he : ν.map (fun z => c*z+d) = (ν.map (fun z => c*z)).map (· + d) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  change charFun ν (a*t)*charFun ν (b*t) = charFun (ν.map (fun z => c*z+d)) t
  rw [he,charFun_map_add_const,charFun_map_mul]
  rw [stableLevyContinuousExponentLaw_characteristic α p (a*t) hα hα2 hp0 hp1,
    stableLevyContinuousExponentLaw_characteristic α p (b*t) hα hα2 hp0 hp1,
    stableLevyContinuousExponentLaw_characteristic α p (c*t) hα hα2 hp0 hp1,
    ← Complex.exp_add,← Complex.exp_add]
  refine congrArg Complex.exp ?_
  have hA := stableLevy_exponent_scaling α p a t hα hα2 hp0 hp1 ha
  have hB := stableLevy_exponent_scaling α p b t hα hα2 hp0 hp1 hb
  have hC := stableLevy_exponent_scaling α p c t hα hα2 hp0 hp1
    (stableLevyStableScale_pos α a b ha hb)
  rw [stableLevyStableScale_power α a b hα ha hb] at hC
  simp only [Real.inner_apply,starRingEnd_apply,star_trivial]
  dsimp [d,stableLevyStableShift]
  push_cast at hC ⊢
  linear_combination -hA-hB+hC

theorem stableLevy_weighted_product_law (α p a b : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    let ν : Measure ℝ := stableLevyContinuousExponentLaw α p hα hα2 hp0 hp1
    (ν.prod ν).map (fun z => a*z.1+b*z.2) =
      ν.map (fun z => stableLevyStableScale α a b*z+stableLevyStableShift α p a b) := by
  intro ν
  exact (stableLevy_weighted_copies_hasLaw (ν.prod ν) Prod.fst Prod.snd α p a b hα hα2 hp0 hp1 ha hb
    measurePreserving_fst.hasLaw measurePreserving_snd.hasLaw
    (indepFun_prod measurable_id measurable_id)).map_eq

end ProSto.Basics
