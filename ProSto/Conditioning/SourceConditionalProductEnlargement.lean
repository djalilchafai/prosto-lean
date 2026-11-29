import Mathlib

/-! Product-space enlargement from `ch-conditionnement.tex:claim-169-57`
(lines 195–201). On the product probability space, the original coordinate
keeps its law and the new coordinate has any prescribed probability law. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Conditioning

/-- Adjoin a probability-distributed coordinate by taking the product space. -/
noncomputable def sourceProductEnlargement
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure E) : Measure (Ω × E) := P.prod Q

/-- Product enlargement is again a probability space. -/
theorem sourceProductEnlargement_isProbability
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (sourceProductEnlargement P Q) := by
  unfold sourceProductEnlargement
  infer_instance

/-- The original coordinate retains exactly its original distribution. -/
theorem sourceProductEnlargement_fst_map
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure E) [IsProbabilityMeasure Q] :
    (sourceProductEnlargement P Q).map Prod.fst = P := by
  simp [sourceProductEnlargement]

/-- The added coordinate has the prescribed law. -/
theorem sourceProductEnlargement_snd_map
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    (sourceProductEnlargement P Q).map Prod.snd = Q := by
  rw [sourceProductEnlargement, Measure.map_snd_prod, measure_univ, one_smul]

/-- The retained and newly added coordinates are independent. -/
theorem sourceProductEnlargement_coordinates_independent
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IndepFun (Prod.fst : Ω × E → Ω) Prod.snd (sourceProductEnlargement P Q) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_fst.aemeasurable : AEMeasurable Prod.fst (P.prod Q))
    (measurable_snd.aemeasurable : AEMeasurable Prod.snd (P.prod Q))).2
  change (P.prod Q).map (fun z : Ω × E => (z.1, z.2)) =
    ((P.prod Q).map Prod.fst).prod ((P.prod Q).map Prod.snd)
  simp [Measure.map_fst_prod, Measure.map_snd_prod]

end ProSto.Conditioning
