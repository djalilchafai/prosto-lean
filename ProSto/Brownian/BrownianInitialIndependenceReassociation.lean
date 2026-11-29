import Mathlib.Probability.HasLaw

/-! Generic independence reassociation on actual probability laws. If A is
independent of the whole pair (D,Y), and D is independent of Y, then D is
independent of (A,Y). Pairwise independence alone is not used. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Brownian

theorem brownianInitial_independence_reassociate
    {Ω A D Y : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace Y]
    {P : Measure Ω} [IsProbabilityMeasure P] (a : Ω → A) (d : Ω → D) (y : Ω → Y)
    (ha : Measurable a) (hd : Measurable d) (hy : Measurable y)
    (had : IndepFun a (fun ω => (d ω,y ω)) P) (hdy : IndepFun d y P) :
    IndepFun d (fun ω => (a ω,y ω)) P := by
  let μa := P.map a
  let μd := P.map d
  let μy := P.map y
  have hla : HasLaw a μa P := ⟨ha.aemeasurable,rfl⟩
  have hld : HasLaw d μd P := ⟨hd.aemeasurable,rfl⟩
  have hly : HasLaw y μy P := ⟨hy.aemeasurable,rfl⟩
  haveI : IsProbabilityMeasure μa := (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure μd := (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).mpr inferInstance
  haveI : IsProbabilityMeasure μy := (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr inferInstance
  have hpair := hdy.hasLaw_prod hld hly
  have htriple := had.hasLaw_prod hla hpair
  have hswap := (measurePreserving_prodAssoc μd μa μy).comp
    (((Measure.measurePreserving_swap (μ := μa) (ν := μd)).prod (MeasurePreserving.id μy)).comp
      (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μa μd μy)))
  have hperm : HasLaw (fun q : A × D × Y => (q.2.1,(q.1,q.2.2)))
      (μd.prod (μa.prod μy)) (μa.prod (μd.prod μy)) := hswap.hasLaw
  have hay := had.comp measurable_id measurable_snd
  have haylaw := hay.hasLaw_prod hla hly
  exact (indepFun_iff_hasLaw_prodMk_prod hld haylaw).mpr (hperm.comp htriple)

end ProSto.Brownian
