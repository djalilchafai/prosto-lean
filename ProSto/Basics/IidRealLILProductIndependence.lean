import Mathlib

/-! Independence after adjoining an actual independent product coordinate.
This supplies the initial random interval data in the Brownian embedding;
joint independence is obtained from actual product-law identities.
-/

open MeasureTheory ProbabilityTheory

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_product_independence {Ω A U V : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace U] [MeasurableSpace V]
    (P : Measure Ω) (R : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (X : Ω → U) (Y : Ω → V) (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y P) :
    IndepFun (fun z : Ω × A => X z.1) (fun z : Ω × A => (Y z.1, z.2)) (P.prod R) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mpr
  have hfirst : (P.prod R).map (fun z : Ω × A => X z.1) = P.map X := by
    change (P.prod R).map (X ∘ Prod.fst) = P.map X
    rw [← Measure.map_map hX measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hsecond : (P.prod R).map (fun z : Ω × A => (Y z.1, z.2)) = (P.map Y).prod R := by
    change (P.prod R).map (Prod.map Y id) = (P.map Y).prod R
    rw [← Measure.map_prod_map P R hY measurable_id, Measure.map_id]
  rw [hfirst, hsecond]
  have he : (fun z : Ω × A => (X z.1, (Y z.1, z.2))) =
      MeasurableEquiv.prodAssoc ∘ Prod.map (fun ω => (X ω, Y ω)) (id : A → A) := rfl
  rw [he, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (by fun_prop)]
  rw [← Measure.map_prod_map P R (hX.prodMk hY) measurable_id, Measure.map_id,
    hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, Measure.prodAssoc_prod]

end ProSto.Basics
