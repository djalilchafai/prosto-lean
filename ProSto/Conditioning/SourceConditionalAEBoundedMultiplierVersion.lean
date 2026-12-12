import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Bounded B-measurable versions from primitive B-AE measurability and an
AE norm bound, without completing B or the original space. Source context:
conditioning419–421,528–532 and the AE boundedness convention martingales61–65. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def sourceAEBoundedMultiplierVersion {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : MeasurableSpace Ω) (Z : Ω → ℝ)
    (hZ : AEStronglyMeasurable[B] Z P) (C : ℝ) (ω : Ω) : ℝ :=
  if ‖hZ.mk Z ω‖ ≤ max C 0 then hZ.mk Z ω else 0

 theorem sourceAEBoundedMultiplierVersion_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : MeasurableSpace Ω) (Z : Ω → ℝ)
    (hZ : AEStronglyMeasurable[B] Z P) (C : ℝ) :
    Measurable[B] (sourceAEBoundedMultiplierVersion (mΩ:=mΩ) P B Z hZ C) := by
  let : MeasurableSpace Ω := B
  have hm : Measurable (hZ.mk Z) := hZ.stronglyMeasurable_mk.measurable
  change Measurable ({ω | ‖hZ.mk Z ω‖ ≤ max C 0}.piecewise (hZ.mk Z) (fun _ => 0))
  exact hm.piecewise (measurableSet_le hm.norm measurable_const) measurable_const

 theorem sourceAEBoundedMultiplierVersion_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : MeasurableSpace Ω) (Z : Ω → ℝ)
    (hZ : AEStronglyMeasurable[B] Z P) (C : ℝ) (ω : Ω) :
    ‖sourceAEBoundedMultiplierVersion (mΩ:=mΩ) P B Z hZ C ω‖ ≤ max C 0 := by
  unfold sourceAEBoundedMultiplierVersion
  split_ifs with h
  · exact h
  · simpa using le_max_right C 0

 theorem sourceAEBoundedMultiplierVersion_ae_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : MeasurableSpace Ω) (Z : Ω → ℝ)
    (hZ : AEStronglyMeasurable[B] Z P) (C : ℝ) (hbound : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ C) :
    sourceAEBoundedMultiplierVersion (mΩ:=mΩ) P B Z hZ C =ᵐ[P] Z := by
  filter_upwards [hZ.ae_eq_mk,hbound] with ω he hb
  have hm : ‖hZ.mk Z ω‖ ≤ max C 0 := by rw [←he]; exact hb.trans (le_max_left _ _)
  simp only [sourceAEBoundedMultiplierVersion,ite_eq_left hm]
  exact he.symm

 theorem sourceAEBoundedMultiplier_memLp_top {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (Z : Ω → ℝ)
    (hZ : AEStronglyMeasurable[B] Z P) (C : ℝ) (hbound : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ C) :
    MemLp Z ∞ P := by
  let : MeasurableSpace Ω := mΩ
  have hm := (sourceAEBoundedMultiplierVersion_measurable P B Z hZ C).mono hB le_rfl
  have hi : MemLp (sourceAEBoundedMultiplierVersion P B Z hZ C) ∞ P :=
    memLp_top_of_bound hm.aestronglyMeasurable (max C 0)
      (Eventually.of_forall (sourceAEBoundedMultiplierVersion_bound P B Z hZ C))
  exact hi.ae_eq (sourceAEBoundedMultiplierVersion_ae_eq P B Z hZ C hbound)

 theorem sourceAEBoundedMultiplier_iff_memLp_top {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (Z : Ω → ℝ)
    (hZ : AEStronglyMeasurable[B] Z P) :
    (∃ C : ℝ, ∀ᵐ ω ∂P, ‖Z ω‖ ≤ C) ↔ MemLp Z ∞ P := by
  let : MeasurableSpace Ω := mΩ
  constructor
  · rintro ⟨C,hC⟩
    exact sourceAEBoundedMultiplier_memLp_top P B hB Z hZ C hC
  · intro hi
    have ht : eLpNormEssSup Z P < ∞ := by
      simpa only [eLpNorm_exponent_top hi.aestronglyMeasurable] using hi.eLpNorm_lt_top
    obtain ⟨C,hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp ht
    refine ⟨(C:ℝ),?_⟩
    filter_upwards [hC] with ω h
    exact_mod_cast h

end ProSto.Conditioning
