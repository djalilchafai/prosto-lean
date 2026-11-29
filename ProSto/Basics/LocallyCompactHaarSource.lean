import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! ch-rappels.tex:41–44: Haar existence and uniqueness on the full locally
compact Hausdorff domain, with no second-countability premise. -/
open MeasureTheory Measure TopologicalSpace
noncomputable section
namespace ProSto.Basics

@[to_additive rappels_addHaar_exists]
theorem rappels_haar_exists (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] :
    ∃ μ : Measure G, IsHaarMeasure μ ∧ μ.Regular ∧ μ ≠ 0 := by
  let K : PositiveCompacts G := Classical.choice inferInstance
  refine ⟨haarMeasure K,inferInstance,inferInstance,?_⟩
  intro h
  have hs := haarMeasure_self (K₀:=K)
  rw [h] at hs
  simpa using hs

@[to_additive rappels_addHaar_unique]
theorem rappels_haar_unique {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (μ ν : Measure G) [μ.Regular] [ν.Regular]
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    [IsMulLeftInvariant μ] [IsMulLeftInvariant ν] [NeZero μ] [NeZero ν] :
    ∃ c : NNReal, 0 < c ∧ ν = c • μ := by
  letI : IsHaarMeasure μ :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsMulLeftInvariant := inferInstance
      toIsOpenPosMeasure := inferInstance }
  letI : IsHaarMeasure ν :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsMulLeftInvariant := inferInstance
      toIsOpenPosMeasure := inferInstance }
  exact ⟨haarScalarFactor ν μ,haarScalarFactor_pos_of_isHaarMeasure ν μ,
    isMulLeftInvariant_eq_smul_of_regular ν μ⟩

theorem rappels_real_vector_haar (d : ℕ) :
    IsAddHaarMeasure (volume : Measure (Fin d → ℝ)) ∧
    (volume : Measure (Fin d → ℝ)).Regular := by
  exact ⟨inferInstance,inferInstance⟩

end ProSto.Basics
