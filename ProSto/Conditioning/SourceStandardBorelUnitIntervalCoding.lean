import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Order.Interval.Set.IsoIoo

/-! Source occurrence `ch-conditionnement.tex:claim-908-150`, lines 908–920.

This module gives the source's standard-Borel coding into a Borel subset of
the unit interval. The route is the Mathlib representation by a Borel subset
of `ℝ`, followed by an explicit measurable equivalence `ℝ ≃ᵐ (0,1)` and its
measurable embedding into `[0,1]`.
-/

open MeasureTheory Set

namespace ProSto.Conditioning

private noncomputable def affineOpenUnitOrderIso :
    Set.Ioo (-1 : ℝ) 1 ≃o Set.Ioo (0 : ℝ) 1 :=
  StrictMono.orderIsoOfSurjective
    (fun x : Set.Ioo (-1 : ℝ) 1 => ⟨(x.1 + 1) / 2, by
      constructor <;> nlinarith [x.2.1, x.2.2]⟩)
    (by
      intro x y hxy
      change (x.1 + 1) / 2 < (y.1 + 1) / 2
      have hxy' : x.1 < y.1 := hxy
      nlinarith)
    (by
      intro y
      refine ⟨⟨2 * y.1 - 1, ?_⟩, ?_⟩
      · constructor
        · nlinarith [y.2.1]
        · nlinarith [y.2.2]
      · apply Subtype.ext
        ring)

/-- A concrete measurable equivalence from the real line to the open unit
interval. -/
private noncomputable def realOpenUnitMeasurableEquiv : ℝ ≃ᵐ Set.Ioo (0 : ℝ) 1 :=
  ((orderIsoIooNegOneOne ℝ).trans affineOpenUnitOrderIso).toHomeomorph.toMeasurableEquiv

private def openUnitInClosedUnit : Set.Ioo (0 : ℝ) 1 ≃ᵐ
    {x : Set.Icc (0 : ℝ) 1 | 0 < (x : ℝ) ∧ (x : ℝ) < 1} := by
  refine ⟨?_, ?_, ?_⟩
  · refine
      { toFun := fun x => ⟨⟨x.1, ⟨le_of_lt x.2.1, le_of_lt x.2.2⟩⟩, x.2⟩
        invFun := fun x => ⟨x.1.1, x.2⟩
        left_inv := by intro x; rfl
        right_inv := by intro x; cases x; rfl }
  · exact ((measurable_subtype_coe :
      Measurable (fun x : Set.Ioo (0 : ℝ) 1 => (x : ℝ))).subtype_mk).subtype_mk
  · have hOuter : Measurable (fun x :
        {x : Set.Icc (0 : ℝ) 1 | 0 < (x : ℝ) ∧ (x : ℝ) < 1} =>
          (x.1 : Set.Icc (0 : ℝ) 1)) := measurable_subtype_coe
    have hInner : Measurable (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) :=
      measurable_subtype_coe
    exact (hInner.comp hOuter).subtype_mk

private noncomputable def realIntoUnitInterval : ℝ → Set.Icc (0 : ℝ) 1 :=
  fun x => (openUnitInClosedUnit (realOpenUnitMeasurableEquiv x))

private theorem realIntoUnitInterval_measurableEmbedding :
    MeasurableEmbedding realIntoUnitInterval := by
  have hOpen : MeasurableSet
      ({x : Set.Icc (0 : ℝ) 1 | 0 < (x : ℝ) ∧ (x : ℝ) < 1}) := by
    exact (isOpen_Ioo.measurableSet).preimage measurable_subtype_coe
  exact (MeasurableEmbedding.subtype_coe hOpen).comp
    ((openUnitInClosedUnit).measurableEmbedding.comp
      realOpenUnitMeasurableEquiv.measurableEmbedding)

/-- Every standard-Borel space is measurably equivalent to a Borel subset of
the unit interval `[0,1]`. -/
theorem source_standardBorel_measurableEquiv_borelSubset_unitInterval
    (E : Type*) [MeasurableSpace E] [StandardBorelSpace E] :
    ∃ D : Set (Set.Icc (0 : ℝ) 1), MeasurableSet D ∧ Nonempty (E ≃ᵐ D) := by
  obtain ⟨s, hs, ⟨e⟩⟩ := MeasureTheory.exists_subset_real_measurableEquiv E
  let f := realIntoUnitInterval
  let hf := realIntoUnitInterval_measurableEmbedding
  let D : Set (Set.Icc (0 : ℝ) 1) := f '' s
  have hD : MeasurableSet D := by
    exact hf.measurableSet_image' hs
  exact ⟨D, hD, ⟨e.trans (hf.equivImage s)⟩⟩

end ProSto.Conditioning
