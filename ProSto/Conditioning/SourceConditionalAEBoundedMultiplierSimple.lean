import ProSto.Conditioning.SourceConditionalAEBoundedMultiplierVersion
import ProSto.Conditioning.SourceConditionalMultiplierDctSimpleSequence

/-! Actual B-simple approximants to the derived bounded version. Their
bound is raw and common to every n and omega; the convergence to ORIGINAL Z
is on one common original-P full event, not asserted on exceptional points. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Conditioning

def sourceAEBoundedMultiplierSimple {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : MeasurableSpace Ω) (Z : Ω → ℝ)
    (hZ : AEStronglyMeasurable[B] Z P) (C : ℝ) (n : ℕ) : @SimpleFunc Ω B ℝ :=
  sourceBoundedMultiplierSimple B (sourceAEBoundedMultiplierVersion (mΩ:=mΩ) P B Z hZ C)
    (sourceAEBoundedMultiplierVersion_measurable (mΩ:=mΩ) P B Z hZ C) (max C 0) n

 theorem sourceAEBoundedMultiplierSimple_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : MeasurableSpace Ω) (Z : Ω → ℝ)
    (hZ : AEStronglyMeasurable[B] Z P) (C : ℝ) (n : ℕ) (ω : Ω) :
    ‖sourceAEBoundedMultiplierSimple (mΩ:=mΩ) P B Z hZ C n ω‖ ≤ max C 0 := by
  have hh := sourceBoundedMultiplierSimple_bound B
    (sourceAEBoundedMultiplierVersion (mΩ:=mΩ) P B Z hZ C)
    (sourceAEBoundedMultiplierVersion_measurable (mΩ:=mΩ) P B Z hZ C) (max C 0) n ω
  simpa only [sourceAEBoundedMultiplierSimple,max_eq_left (le_max_right C 0)] using hh

 theorem sourceAEBoundedMultiplierSimple_tendsto_version {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : MeasurableSpace Ω) (Z : Ω → ℝ)
    (hZ : AEStronglyMeasurable[B] Z P) (C : ℝ) (ω : Ω) :
    Tendsto (fun n => sourceAEBoundedMultiplierSimple (mΩ:=mΩ) P B Z hZ C n ω) atTop
      (𝓝 (sourceAEBoundedMultiplierVersion (mΩ:=mΩ) P B Z hZ C ω)) := by
  exact sourceBoundedMultiplierSimple_tendsto B _
    (sourceAEBoundedMultiplierVersion_measurable (mΩ:=mΩ) P B Z hZ C) (max C 0)
    (sourceAEBoundedMultiplierVersion_bound (mΩ:=mΩ) P B Z hZ C) ω

 theorem sourceAEBoundedMultiplierSimple_common_limit {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : MeasurableSpace Ω) (Z : Ω → ℝ)
    (hZ : AEStronglyMeasurable[B] Z P) (C : ℝ) (hbound : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ C) :
    ∀ᵐ ω ∂P,
      sourceAEBoundedMultiplierVersion (mΩ:=mΩ) P B Z hZ C ω=Z ω ∧
      Tendsto (fun n => sourceAEBoundedMultiplierSimple (mΩ:=mΩ) P B Z hZ C n ω) atTop (𝓝 (Z ω)) := by
  have hw := sourceAEBoundedMultiplierVersion_ae_eq (mΩ:=mΩ) P B Z hZ C hbound
  filter_upwards [hw] with ω hw
  refine ⟨hw,?_⟩
  rw [←hw]
  exact sourceAEBoundedMultiplierSimple_tendsto_version (mΩ:=mΩ) P B Z hZ C ω

end ProSto.Conditioning
