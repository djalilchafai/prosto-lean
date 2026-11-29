import ProSto.Basics.LocallyCompactInnerHaarRegularization
import ProSto.Basics.LocallyCompactHaarSource

/-! ch-rappels.tex:41–44 under the alternate Radon convention: finite on
compact sets and compact inner regularity on every Borel set. No second
countability or sigma compactness is assumed, and regular Haar is not silently
identified with this separately constructed measure. -/
open MeasureTheory Measure TopologicalSpace
noncomputable section
namespace ProSto.Basics

@[to_additive rappels_innerAddHaar_exists]
theorem rappels_innerHaar_exists (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] :
    ∃ μ : Measure G, IsHaarMeasure μ ∧ μ.InnerRegular ∧ μ ≠ 0 := by
  obtain ⟨μ,hH,hR,hN⟩ := rappels_haar_exists G
  letI := hH
  letI := hR
  letI : NeZero μ := ⟨hN⟩
  let ν := innerHaarRegularization μ
  letI : IsMulLeftInvariant ν := innerHaarRegularization_mulLeftInvariant μ
  letI : NeZero ν := ⟨innerHaarRegularization_ne_zero μ⟩
  refine ⟨ν,?_,inferInstance,NeZero.ne ν⟩
  exact { toIsFiniteMeasureOnCompacts := inferInstance
          toIsMulLeftInvariant := inferInstance
          toIsOpenPosMeasure := inferInstance }

@[to_additive rappels_innerAddHaar_unique]
theorem rappels_innerHaar_unique {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (μ ν : Measure G) [μ.InnerRegular] [ν.InnerRegular]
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
    isMulLeftInvariant_eq_smul_of_innerRegular ν μ⟩

theorem rappels_real_vector_innerHaar (d : ℕ) :
    IsAddHaarMeasure (volume : Measure (Fin d → ℝ)) ∧
    (volume : Measure (Fin d → ℝ)).InnerRegular := by
  exact ⟨inferInstance,inferInstance⟩

theorem rappels_real_vector_innerRegularization (d : ℕ) :
    innerHaarRegularization (volume : Measure (Fin d → ℝ)) = volume :=
  innerHaarRegularization_eq_of_innerRegular volume

end ProSto.Basics
