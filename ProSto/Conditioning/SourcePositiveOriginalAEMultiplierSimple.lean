import ProSto.Conditioning.SourceConditionalMultiplierPositiveVersions
import Mathlib.MeasureTheory.Function.SimpleFunc

/-! Original-P positive B-AE multipliers for the simple/MCT proof at
ch-conditionnement.tex529–532. The raw B-version and its actual finite-valued
simple approximants are constructed, without replacing P by P.trim. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Conditioning

def sourcePositiveOriginalAEMultiplierVersion {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : MeasurableSpace Ω) (Z : Ω → ℝ≥0∞)
    (hZ : AEStronglyMeasurable[B] Z P) : Ω → ℝ≥0∞ := hZ.mk Z

lemma sourcePositiveOriginalAEMultiplierVersion_measurable {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : MeasurableSpace Ω)
    (Z : Ω → ℝ≥0∞) (hZ : AEStronglyMeasurable[B] Z P) :
    Measurable[B] (sourcePositiveOriginalAEMultiplierVersion (mΩ:=mΩ) P B Z hZ) :=
  hZ.stronglyMeasurable_mk.measurable

lemma sourcePositiveOriginalAEMultiplierVersion_ae_eq {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : MeasurableSpace Ω)
    (Z : Ω → ℝ≥0∞) (hZ : AEStronglyMeasurable[B] Z P) :
    sourcePositiveOriginalAEMultiplierVersion (mΩ:=mΩ) P B Z hZ =ᵐ[P] Z := hZ.ae_eq_mk.symm

def sourcePositiveOriginalAEMultiplierSimple {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : MeasurableSpace Ω) (Z : Ω → ℝ≥0∞)
    (hZ : AEStronglyMeasurable[B] Z P) (n : ℕ) : @SimpleFunc Ω B ℝ≥0∞ :=
  @SimpleFunc.eapprox Ω B (sourcePositiveOriginalAEMultiplierVersion (mΩ:=mΩ) P B Z hZ) n

lemma sourcePositiveOriginalAEMultiplierSimple_monotone {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : MeasurableSpace Ω)
    (Z : Ω → ℝ≥0∞) (hZ : AEStronglyMeasurable[B] Z P) (ω : Ω) :
    Monotone (fun n => sourcePositiveOriginalAEMultiplierSimple (mΩ:=mΩ) P B Z hZ n ω) := by
  intro i j hij
  exact SimpleFunc.monotone_eapprox _ hij ω

lemma sourcePositiveOriginalAEMultiplierSimple_lt_top {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : MeasurableSpace Ω)
    (Z : Ω → ℝ≥0∞) (hZ : AEStronglyMeasurable[B] Z P) (n : ℕ) (ω : Ω) :
    sourcePositiveOriginalAEMultiplierSimple (mΩ:=mΩ) P B Z hZ n ω < ∞ :=
  SimpleFunc.eapprox_lt_top _ n ω

lemma sourcePositiveOriginalAEMultiplierSimple_iSup {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : MeasurableSpace Ω)
    (Z : Ω → ℝ≥0∞) (hZ : AEStronglyMeasurable[B] Z P) (ω : Ω) :
    (⨆ n, sourcePositiveOriginalAEMultiplierSimple (mΩ:=mΩ) P B Z hZ n ω) =
      sourcePositiveOriginalAEMultiplierVersion (mΩ:=mΩ) P B Z hZ ω := by
  letI : MeasurableSpace Ω := B
  exact SimpleFunc.iSup_eapprox_apply hZ.stronglyMeasurable_mk.measurable ω

lemma sourcePositiveOriginalAEMultiplierSimple_tendsto {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : MeasurableSpace Ω)
    (Z : Ω → ℝ≥0∞) (hZ : AEStronglyMeasurable[B] Z P) (ω : Ω) :
    Tendsto (fun n => sourcePositiveOriginalAEMultiplierSimple (mΩ:=mΩ) P B Z hZ n ω) atTop
      (𝓝 (sourcePositiveOriginalAEMultiplierVersion (mΩ:=mΩ) P B Z hZ ω)) := by
  letI : MeasurableSpace Ω := B
  exact SimpleFunc.tendsto_eapprox hZ.stronglyMeasurable_mk.measurable ω

lemma sourcePositiveOriginalAEMultiplierSimple_common_limit {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : MeasurableSpace Ω)
    (Z : Ω → ℝ≥0∞) (hZ : AEStronglyMeasurable[B] Z P) :
    ∀ᵐ ω ∂P, sourcePositiveOriginalAEMultiplierVersion (mΩ:=mΩ) P B Z hZ ω=Z ω ∧
      (⨆ n, sourcePositiveOriginalAEMultiplierSimple (mΩ:=mΩ) P B Z hZ n ω)=Z ω ∧
      Tendsto (fun n => sourcePositiveOriginalAEMultiplierSimple (mΩ:=mΩ) P B Z hZ n ω) atTop
        (𝓝 (Z ω)) := by
  filter_upwards [sourcePositiveOriginalAEMultiplierVersion_ae_eq (mΩ:=mΩ) P B Z hZ] with ω hω
  refine ⟨hω,(sourcePositiveOriginalAEMultiplierSimple_iSup (mΩ:=mΩ) P B Z hZ ω).trans hω,?_⟩
  rw [← hω]
  exact sourcePositiveOriginalAEMultiplierSimple_tendsto (mΩ:=mΩ) P B Z hZ ω

lemma sourcePositiveOriginalAEMultiplier_aemeasurable {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (Z : Ω → ℝ≥0∞) (hZ : AEStronglyMeasurable[B] Z P) : AEMeasurable[mΩ] Z P := by
  exact ((sourcePositiveOriginalAEMultiplierVersion_measurable (mΩ:=mΩ) P B Z hZ).mono hB le_rfl).aemeasurable.congr
    (sourcePositiveOriginalAEMultiplierVersion_ae_eq (mΩ:=mΩ) P B Z hZ)

lemma sourcePositiveOriginalAEMultiplier_product_transport {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : MeasurableSpace Ω)
    (Z : Ω → ℝ≥0∞) (hZ : AEStronglyMeasurable[B] Z P) (T : Ω → ℝ≥0∞) :
    (fun ω => T ω*Z ω) =ᵐ[P]
      fun ω => T ω*sourcePositiveOriginalAEMultiplierVersion (mΩ:=mΩ) P B Z hZ ω := by
  exact (sourcePositiveOriginalAEMultiplierVersion_ae_eq (mΩ:=mΩ) P B Z hZ).mono
    (fun ω hω => congrArg (fun z : ℝ≥0∞ => T ω*z) hω.symm)

theorem sourcePositiveOriginalAEMultiplier_iff_measurable_version {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : MeasurableSpace Ω)
    (Z : Ω → ℝ≥0∞) :
    AEStronglyMeasurable[B] Z P ↔
      ∃ W : Ω → ℝ≥0∞, Measurable[B] W ∧ W =ᵐ[P] Z := by
  constructor
  · intro hZ
    exact ⟨sourcePositiveOriginalAEMultiplierVersion (mΩ:=mΩ) P B Z hZ,
      sourcePositiveOriginalAEMultiplierVersion_measurable (mΩ:=mΩ) P B Z hZ,
      sourcePositiveOriginalAEMultiplierVersion_ae_eq (mΩ:=mΩ) P B Z hZ⟩
  · rintro ⟨W,hW,he⟩
    have hs : StronglyMeasurable[B] W := by
      letI : MeasurableSpace Ω := B
      exact hW.stronglyMeasurable
    exact hs.aestronglyMeasurable.congr he

end ProSto.Conditioning
