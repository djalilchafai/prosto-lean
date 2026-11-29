import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! If the information in a field is independent of Y, any event of that
field already determined by (X,Y), with X observable there, has a
representative determined by X alone. This uses a section of the product law. -/
open MeasureTheory ProbabilityTheory Set Filter

namespace ProSto.Brownian

theorem remove_independent_future {Ω E U : Type*} [mΩ : MeasurableSpace Ω]
    [mE : MeasurableSpace E] [mU : MeasurableSpace U] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : MeasurableSpace Ω) (hG : G ≤ mΩ) (X : Ω → E) (Y : Ω → U)
    (hX : Measurable[G] X) (hY : Measurable[mΩ] Y)
    (hi : Indep G (MeasurableSpace.comap Y mU) P)
    (A : Set Ω) (hA : MeasurableSet[G] A)
    (hpair : MeasurableSet[MeasurableSpace.comap (fun ω => (X ω,Y ω)) inferInstance] A) :
    ∃ D : Set E, MeasurableSet D ∧ A =ᵐ[P] X ⁻¹' D := by
  classical
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨S,hS,he⟩ := hpair
  let Z := fun ω => (X ω, ω ∈ A)
  have hmZ : Measurable[G] Z := by
    letI : MeasurableSpace Ω := G
    exact hX.prodMk (measurableSet_setOfPred.mp hA)
  have hmZa := hmZ.mono hG le_rfl
  let μ := P.map Z
  let ν := P.map Y
  have hZlaw : HasLaw Z μ P := ⟨hmZa.aemeasurable,rfl⟩
  have hYlaw : HasLaw Y ν P := ⟨hY.aemeasurable,rfl⟩
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hmZa.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hZY : IndepFun Z Y P := indep_of_indep_of_le_left hi hmZ.comap_le
  have hl := (indepFun_iff_hasLaw_prodMk_prod hZlaw hYlaw).mp hZY
  let p := fun (z : E × Prop) (y : U) => z.2 ↔ (z.1,y) ∈ S
  have hm : Measurable (fun v : (E × Prop) × U => p v.1 v.2) :=
    (measurable_snd.comp measurable_fst).iff (measurableSet_setOfPred.mp
      (hS.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hall : ∀ᵐ v ∂μ.prod ν, p v.1 v.2 := by
    apply (hl.ae_iff hm).mp
    exact ae_of_all _ fun ω => by change (ω ∈ A ↔ (X ω,Y ω) ∈ S); rw [← he]; rfl
  have hs := (Measure.ae_ae_comm (measurableSet_setOfPred.mpr hm)).mp (Measure.ae_ae_of_ae_prod hall)
  obtain ⟨y,hy⟩ := hs.exists
  refine ⟨(fun x => (x,y)) ⁻¹' S,hS.preimage (measurable_id.prodMk measurable_const),?_⟩
  have hmy : Measurable (fun z : E × Prop => p z y) := hm.comp (measurable_id.prodMk measurable_const)
  exact ((hZlaw.ae_iff hmy).mpr hy).mono fun _ h => propext h

end ProSto.Brownian
