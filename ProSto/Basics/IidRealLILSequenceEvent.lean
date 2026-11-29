import ProSto.Basics.IidRealLILScaleRatio

/-! The LIL is a measurable event of the actual countable sequence of
increments. This permits transport to an arbitrary original probability
space by equality of whole iid laws, without a coupling hypothesis. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Basics

def iidRealLILSequenceEvent (v : ℝ) (x : ℕ → ℝ) : Prop :=
  liminf (fun n => (((∑ k ∈ Finset.range n, x k) /
    iidRealLILWalkScale v n : ℝ) : EReal)) atTop = -1 ∧
  limsup (fun n => (((∑ k ∈ Finset.range n, x k) /
    iidRealLILWalkScale v n : ℝ) : EReal)) atTop = 1

theorem iidRealLILSequenceEvent_measurable (v : ℝ) : Measurable (iidRealLILSequenceEvent v) := by
  have hm (n : ℕ) : Measurable (fun x : ℕ → ℝ =>
      (((∑ k ∈ Finset.range n, x k) / iidRealLILWalkScale v n : ℝ) : EReal)) :=
    measurable_coe_real_ereal.comp ((Finset.measurable_sum _ (fun k _ => measurable_pi_apply k)).div_const _)
  exact measurableSet_setOfPred.1 ((measurableSet_eq_fun (Measurable.liminf hm) measurable_const).inter
    (measurableSet_eq_fun (Measurable.limsup hm) measurable_const))

theorem iidRealLIL_transfer_iid_event {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : ℕ → Ω → ℝ) (Y : ℕ → Ω' → ℝ)
    (hi : iIndepFun X P) (hi' : iIndepFun Y P')
    (hl : ∀ n, HasLaw (X n) ν P) (hl' : ∀ n, HasLaw (Y n) ν P') (v : ℝ)
    (hY : ∀ᵐ ω ∂P', iidRealLILSequenceEvent v (fun n => Y n ω)) :
    ∀ᵐ ω ∂P, iidRealLILSequenceEvent v (fun n => X n ω) := by
  have hXlaw := hi.hasLaw_infinitePi hl (aemeasurable_pi_iff.mpr fun n => (hl n).aemeasurable)
  have hYlaw := hi'.hasLaw_infinitePi hl' (aemeasurable_pi_iff.mpr fun n => (hl' n).aemeasurable)
  exact (hXlaw.ae_iff (iidRealLILSequenceEvent_measurable v)).mpr
    ((hYlaw.ae_iff (iidRealLILSequenceEvent_measurable v)).mp hY)

end ProSto.Basics
