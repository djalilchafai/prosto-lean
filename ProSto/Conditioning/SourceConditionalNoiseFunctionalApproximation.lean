import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Bounded monotone simple approximation for the archived functional
monotone-class route583–587. The approximants are actual real simple
functions, increasing pointwise, with a derived common bound and limit.
No approximation, monotonicity or convergence contract is assumed. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Conditioning

def sourceNoiseFunctionalSimple {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (C : ℝ) (n : ℕ) : SimpleFunc α ℝ :=
  (SimpleFunc.eapprox (fun a => ENNReal.ofReal (f a+max C 0)) n).map ENNReal.toReal -
    SimpleFunc.const α (max C 0)

 theorem sourceNoiseFunctionalSimple_apply {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (C : ℝ) (n : ℕ) (a : α) :
    sourceNoiseFunctionalSimple f C n a=
      (SimpleFunc.eapprox (fun a => ENNReal.ofReal (f a+max C 0)) n a).toReal-max C 0 := rfl

 theorem sourceNoiseFunctionalSimple_monotone {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (C : ℝ) (a : α) :
    Monotone (fun n => sourceNoiseFunctionalSimple f C n a) := by
  intro i j hij
  change sourceNoiseFunctionalSimple f C i a ≤ sourceNoiseFunctionalSimple f C j a
  rw [sourceNoiseFunctionalSimple_apply,sourceNoiseFunctionalSimple_apply]
  exact sub_le_sub_right (ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top _ j a).ne
    (SimpleFunc.monotone_eapprox _ hij a)) _

 theorem sourceNoiseFunctionalSimple_bound {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ a, ‖f a‖ ≤ C)
    (n : ℕ) (a : α) : ‖sourceNoiseFunctionalSimple f C n a‖ ≤ max C 0 := by
  have hfa : |f a| ≤ max C 0 := (hb a).trans (le_max_left C 0)
  have hpos : 0 ≤ f a+max C 0 := by linarith [(abs_le.mp hfa).1]
  have hup : f a+max C 0 ≤ 2*max C 0 := by linarith [(abs_le.mp hfa).2]
  have hm : Measurable (fun a => ENNReal.ofReal (f a+max C 0)) :=
    ENNReal.measurable_ofReal.comp (hf.add measurable_const)
  have he : SimpleFunc.eapprox (fun a => ENNReal.ofReal (f a+max C 0)) n a ≤
      ENNReal.ofReal (f a+max C 0) := by
    rw [←SimpleFunc.iSup_eapprox_apply hm a]
    exact le_iSup (fun n => SimpleFunc.eapprox (fun a => ENNReal.ofReal (f a+max C 0)) n a) n
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rw [ENNReal.toReal_ofReal hpos] at hr
  have hlo := ENNReal.toReal_nonneg (a:=SimpleFunc.eapprox (fun a => ENNReal.ofReal (f a+max C 0)) n a)
  rw [sourceNoiseFunctionalSimple_apply,Real.norm_eq_abs,abs_le]
  constructor <;> linarith

 theorem sourceNoiseFunctionalSimple_tendsto {α : Type*} [MeasurableSpace α]
    (f : α → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ a, ‖f a‖ ≤ C) (a : α) :
    Tendsto (fun n => sourceNoiseFunctionalSimple f C n a) atTop (𝓝 (f a)) := by
  have hfa : |f a| ≤ max C 0 := (hb a).trans (le_max_left C 0)
  have hpos : 0 ≤ f a+max C 0 := by linarith [(abs_le.mp hfa).1]
  have hm : Measurable (fun a => ENNReal.ofReal (f a+max C 0)) :=
    ENNReal.measurable_ofReal.comp (hf.add measurable_const)
  have ht := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp (SimpleFunc.tendsto_eapprox hm a)
  have hs := ht.sub_const (max C 0)
  change Tendsto (fun n => (SimpleFunc.eapprox (fun a => ENNReal.ofReal (f a+max C 0)) n a).toReal-max C 0) atTop (𝓝 (f a))
  simpa only [Function.comp_apply,ENNReal.toReal_ofReal hpos,add_sub_cancel_right] using hs

end ProSto.Conditioning
