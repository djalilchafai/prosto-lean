import ProSto.Brownian.EnglishMonotoneClassCounterexample

/-! French Brownian germ-law footnote633–638 / English620–624: independence of X from Y
and from Z separately does not imply independence of X from the pair.
This is an actual bounded finite probability model, not a supplied failure. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Brownian
open EnglishMonotoneClass

theorem source_pairwise_independence_not_joint :
    IsProbabilityMeasure law ∧ Measurable parity ∧ Measurable left ∧ Measurable right ∧
    IndepFun parity left law ∧ IndepFun parity right law ∧
    ¬ IndepFun parity (fun i => (left i,right i)) law := by
  refine ⟨inferInstance,measurable_parity,measurable_left,measurable_right,
    left_independent.symm,right_independent.symm,?_⟩
  intro h
  apply sum_not_independent
  simpa only [Function.comp_def,id_eq,Pi.add_apply] using
    h.symm.comp (measurable_fst.add measurable_snd) measurable_id

end ProSto.Brownian
