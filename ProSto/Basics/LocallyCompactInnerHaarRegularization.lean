import ProSto.Basics.LocallyCompactInnerHaarDirected
import Mathlib.Topology.Sets.Compacts
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Compact inner regularization of a regular Borel measure. This constructs
a separate measure and does not identify the two Radon conventions. -/
open MeasureTheory Measure Set TopologicalSpace
open scoped ENNReal
noncomputable section
namespace ProSto.Basics

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

theorem innerHaarCompactRestrictions_mono (μ : Measure X) :
    Monotone (fun K : Compacts X => μ.restrict (K : Set X)) :=
  fun _ _ h => Measure.restrict_mono_set μ h

def innerHaarRegularization (μ : Measure X) : Measure X :=
  innerHaarDirectedMeasure (fun K : Compacts X => μ.restrict (K : Set X))
    (innerHaarCompactRestrictions_mono μ)

theorem innerHaarRegularization_apply (μ : Measure X) (A : Set X) (hA : MeasurableSet A) :
    innerHaarRegularization μ A = ⨆ K : Compacts X, μ (A ∩ (K : Set X)) := by
  rw [innerHaarRegularization, innerHaarDirectedMeasure_apply _ _ A hA]
  congr 1
  funext K
  exact Measure.restrict_apply hA

theorem innerHaarRegularization_le (μ : Measure X) : innerHaarRegularization μ ≤ μ := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [innerHaarRegularization_apply μ A hA]
  exact iSup_le fun _ => measure_mono inter_subset_left

theorem innerHaarRegularization_compact [T2Space X] [BorelSpace X]
    (μ : Measure X) {K : Set X} (hK : IsCompact K) :
    innerHaarRegularization μ K = μ K := by
  apply le_antisymm (innerHaarRegularization_le μ K)
  rw [innerHaarRegularization_apply μ K hK.measurableSet]
  exact le_iSup_of_le (⟨K,hK⟩ : Compacts X) (by simp)

theorem innerHaarRegularization_eq_of_innerRegular [T2Space X] [BorelSpace X]
    (μ : Measure X) [μ.InnerRegular] : innerHaarRegularization μ = μ := by
  apply Measure.ext
  intro A hA
  refine le_antisymm (innerHaarRegularization_le μ A) ?_
  rw [hA.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => ?_
  rw [← innerHaarRegularization_compact μ hK]
  exact measure_mono hKA

instance innerHaarRegularization_finiteCompacts
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (innerHaarRegularization μ) :=
  ⟨fun {K} hK => (innerHaarRegularization_le μ K).trans_lt hK.measure_lt_top⟩

instance innerHaarRegularization_innerRegular [T2Space X] [BorelSpace X]
    (μ : Measure X) [μ.Regular] : (innerHaarRegularization μ).InnerRegular := by
  constructor
  intro A hA r hr
  rw [innerHaarRegularization_apply μ A hA] at hr
  obtain ⟨K,hK⟩ := lt_iSup_iff.mp hr
  have hfin : μ (A ∩ (K : Set X)) ≠ ∞ :=
    ne_top_of_le_ne_top K.isCompact.measure_lt_top.ne (measure_mono inter_subset_right)
  obtain ⟨L,hLA,hL,hrL⟩ := (hA.inter K.isCompact.measurableSet).exists_lt_isCompact_of_ne_top hfin hK
  exact ⟨L,hLA.trans inter_subset_left,hL,by rwa [innerHaarRegularization_compact μ hL]⟩

theorem innerHaarRegularization_ne_zero [T2Space X] [BorelSpace X]
    (μ : Measure X) [μ.Regular] [NeZero μ] : innerHaarRegularization μ ≠ 0 := by
  obtain ⟨K,hK,hN⟩ := (Measure.Regular.exists_isCompact_not_null (μ := μ)).mpr (NeZero.ne μ)
  intro hzero
  apply hN
  rw [← innerHaarRegularization_compact μ hK,hzero]
  simp

@[to_additive innerHaarRegularization_addLeftInvariant]
theorem innerHaarRegularization_mulLeftInvariant
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.Regular] [IsMulLeftInvariant μ] :
    IsMulLeftInvariant (innerHaarRegularization μ) := by
  constructor
  intro g
  let e := Homeomorph.mulLeft g
  haveI : (Measure.map e (innerHaarRegularization μ)).InnerRegular :=
    Measure.InnerRegular.map e
  apply Measure.ext
  intro A hA
  apply Measure.InnerRegularWRT.eq_of_innerRegularWRT_of_forall_eq
    (μ := Measure.map e (innerHaarRegularization μ))
    (ν := innerHaarRegularization μ)
    Measure.InnerRegular.innerRegular Measure.InnerRegular.innerRegular _ hA
  intro K hK
  rw [Measure.map_apply e.continuous.measurable hK.measurableSet,
    innerHaarRegularization_compact μ ((e.isCompact_preimage).mpr hK),
    innerHaarRegularization_compact μ hK]
  exact measure_preimage_mul μ g K

end ProSto.Basics
