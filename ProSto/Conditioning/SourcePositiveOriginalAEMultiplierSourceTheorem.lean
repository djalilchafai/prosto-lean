import ProSto.Conditioning.SourcePositiveOriginalAEMultiplierMctLimits
import ProSto.Conditioning.SourcePositiveOriginalAEMultiplierSimpleTests

/-! The positive simple/MCT route at ch-conditionnement.tex529–532 on the
original-P B-AE domain. Versions, finite simple tests, common AE approximation,
both actual original-Z MCT limits, product transports and the final identity
are derived conclusions. No trim, completeness, moment or limit contract is
an input. The signed bounded/DCT branch remains a separate accepted packet. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Conditioning

def SourcePositiveOriginalAEMultiplierResult {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X Z : Ω → ℝ≥0∞) (hX : AEMeasurable[mΩ] X P) : Prop :=
  let Y := sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB X hX
  ∃ (W : Ω → ℝ≥0∞) (F : ℕ → @SimpleFunc Ω B ℝ≥0∞),
    Measurable[B] W ∧ W =ᵐ[P] Z ∧
    (∀ n ω, F n ω < ∞) ∧ (∀ ω, Monotone (fun n => F n ω)) ∧
    (∀ ω, (⨆ n, F n ω)=W ω) ∧
    (∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (W ω))) ∧
    (∀ᵐ ω ∂P, W ω=Z ω ∧ (⨆ n, F n ω)=Z ω ∧
      Tendsto (fun n => F n ω) atTop (𝓝 (Z ω))) ∧
    (∀ n, (∫⁻ ω, X ω*F n ω ∂P) = ∫⁻ ω, Y ω*F n ω ∂P) ∧
    AEMeasurable[mΩ] (fun ω => X ω*Z ω) P ∧
    AEMeasurable[mΩ] (fun ω => Y ω*Z ω) P ∧
    ((fun ω => X ω*Z ω) =ᵐ[P] fun ω => X ω*W ω) ∧
    ((fun ω => Y ω*Z ω) =ᵐ[P] fun ω => Y ω*W ω) ∧
    Tendsto (fun n => ∫⁻ ω, X ω*F n ω ∂P) atTop (𝓝 (∫⁻ ω, X ω*Z ω ∂P)) ∧
    Tendsto (fun n => ∫⁻ ω, Y ω*F n ω ∂P) atTop (𝓝 (∫⁻ ω, Y ω*Z ω ∂P)) ∧
    (∫⁻ ω, X ω*Z ω ∂P) = ∫⁻ ω, Y ω*Z ω ∂P

theorem sourcePositiveOriginalAEMultiplier_simple_mct {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ≥0∞)
    (hX : AEMeasurable[mΩ] X P) (hZ : AEStronglyMeasurable[B] Z P) :
    SourcePositiveOriginalAEMultiplierResult (mΩ:=mΩ) P B hB X Z hX := by
  letI : MeasurableSpace Ω := mΩ
  let W := sourcePositiveOriginalAEMultiplierVersion (mΩ:=mΩ) P B Z hZ
  let F := sourcePositiveOriginalAEMultiplierSimple (mΩ:=mΩ) P B Z hZ
  let Y := sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB X hX
  have hYB : Measurable[B] Y := sourcePositiveCandidate_measurable P B hB _ hX.measurable_mk
  have hY : AEMeasurable[mΩ] Y P := (hYB.mono hB le_rfl).aemeasurable
  have hRaw := sourcePositiveOriginalAEMultiplier_lintegral_limit (mΩ:=mΩ) P B hB Z hZ X hX
  have hCond := sourcePositiveOriginalAEMultiplier_lintegral_limit (mΩ:=mΩ) P B hB Z hZ Y hY
  have hTests (n : ℕ) : (∫⁻ ω, X ω*F n ω ∂P) = ∫⁻ ω, Y ω*F n ω ∂P :=
    sourcePositiveOriginalAEMultiplier_simple_tests (mΩ:=mΩ) P B hB X hX (F n)
  refine ⟨W,F,sourcePositiveOriginalAEMultiplierVersion_measurable (mΩ:=mΩ) P B Z hZ,
    sourcePositiveOriginalAEMultiplierVersion_ae_eq (mΩ:=mΩ) P B Z hZ,
    sourcePositiveOriginalAEMultiplierSimple_lt_top (mΩ:=mΩ) P B Z hZ,
    sourcePositiveOriginalAEMultiplierSimple_monotone (mΩ:=mΩ) P B Z hZ,
    sourcePositiveOriginalAEMultiplierSimple_iSup (mΩ:=mΩ) P B Z hZ,
    sourcePositiveOriginalAEMultiplierSimple_tendsto (mΩ:=mΩ) P B Z hZ,
    sourcePositiveOriginalAEMultiplierSimple_common_limit (mΩ:=mΩ) P B Z hZ,
    hTests,hRaw.1,hCond.1,
    sourcePositiveOriginalAEMultiplier_product_transport (mΩ:=mΩ) P B Z hZ X,
    sourcePositiveOriginalAEMultiplier_product_transport (mΩ:=mΩ) P B Z hZ Y,
    hRaw.2,hCond.2,?_⟩
  apply tendsto_nhds_unique hRaw.2
  have he : (fun n => ∫⁻ ω, X ω*F n ω ∂P)=(fun n => ∫⁻ ω, Y ω*F n ω ∂P) := funext hTests
  change Tendsto (fun n => ∫⁻ ω, X ω*F n ω ∂P) atTop (𝓝 (∫⁻ ω, Y ω*Z ω ∂P))
  rw [he]
  exact hCond.2

theorem sourcePositiveOriginalAEMultiplier_identity {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ≥0∞)
    (hX : AEMeasurable[mΩ] X P) (hZ : AEStronglyMeasurable[B] Z P) :
    (∫⁻ ω, X ω*Z ω ∂P) =
      ∫⁻ ω, sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB X hX ω*Z ω ∂P := by
  obtain ⟨W,F,hW,he,hFin,hMono,hSup,hLim,hCommon,hTests,hXZ,hYZ,hProd,hCProd,hRaw,hCond,hEq⟩ :=
    sourcePositiveOriginalAEMultiplier_simple_mct (mΩ:=mΩ) P B hB X Z hX hZ
  exact hEq

theorem sourcePositiveOriginalAEMultiplier_raw_source_identity {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ≥0∞)
    (hX : Measurable[mΩ] X) (hZ : AEStronglyMeasurable[B] Z P) :
    (∫⁻ ω, X ω*Z ω ∂P) =
      ∫⁻ ω, sourcePositiveConditionalCandidate P B hB X hX ω*Z ω ∂P := by
  have he := sourcePositiveAECandidate_eq_raw (mΩ:=mΩ) P B hB X X hX.aemeasurable hX
    (EventuallyEq.rfl : X =ᵐ[P] X)
  exact (sourcePositiveOriginalAEMultiplier_identity (mΩ:=mΩ) P B hB X Z hX.aemeasurable hZ).trans
    (lintegral_congr_ae (he.mono (fun ω hω => congrArg (fun y : ℝ≥0∞ => y*Z ω) hω)))

theorem sourcePositiveOriginalAEMultiplier_raw_source_simple_mct {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ≥0∞)
    (hX : Measurable[mΩ] X) (hZ : AEStronglyMeasurable[B] Z P) :
    ∃ F : ℕ → @SimpleFunc Ω B ℝ≥0∞,
      (∀ n ω, F n ω < ∞) ∧
      (∀ᵐ ω ∂P, Monotone (fun n => F n ω) ∧ (⨆ n, F n ω)=Z ω ∧
        Tendsto (fun n => F n ω) atTop (𝓝 (Z ω))) ∧
      (∀ n, (∫⁻ ω, X ω*F n ω ∂P) =
        ∫⁻ ω, sourcePositiveConditionalCandidate P B hB X hX ω*F n ω ∂P) ∧
      AEMeasurable[mΩ] (fun ω => X ω*Z ω) P ∧
      AEMeasurable[mΩ] (fun ω => sourcePositiveConditionalCandidate P B hB X hX ω*Z ω) P ∧
      Tendsto (fun n => ∫⁻ ω, X ω*F n ω ∂P) atTop (𝓝 (∫⁻ ω, X ω*Z ω ∂P)) ∧
      Tendsto (fun n => ∫⁻ ω, sourcePositiveConditionalCandidate P B hB X hX ω*F n ω ∂P)
        atTop (𝓝 (∫⁻ ω, sourcePositiveConditionalCandidate P B hB X hX ω*Z ω ∂P)) ∧
      (∫⁻ ω, X ω*Z ω ∂P)=∫⁻ ω, sourcePositiveConditionalCandidate P B hB X hX ω*Z ω ∂P := by
  letI : MeasurableSpace Ω := mΩ
  let F := sourcePositiveOriginalAEMultiplierSimple (mΩ:=mΩ) P B Z hZ
  let Y := sourcePositiveConditionalCandidate P B hB X hX
  have hY : Measurable[mΩ] Y := (sourcePositiveCandidate_measurable P B hB X hX).mono hB le_rfl
  have hRaw := sourcePositiveOriginalAEMultiplier_lintegral_limit (mΩ:=mΩ) P B hB Z hZ X hX.aemeasurable
  have hCond := sourcePositiveOriginalAEMultiplier_lintegral_limit (mΩ:=mΩ) P B hB Z hZ Y hY.aemeasurable
  have hTests (n : ℕ) : (∫⁻ ω, X ω*F n ω ∂P) = ∫⁻ ω, Y ω*F n ω ∂P :=
    sourcePositiveOriginalAEMultiplier_raw_simple_tests (mΩ:=mΩ) P B hB X hX (F n)
  refine ⟨F,sourcePositiveOriginalAEMultiplierSimple_lt_top (mΩ:=mΩ) P B Z hZ,
    (sourcePositiveOriginalAEMultiplierSimple_common_limit (mΩ:=mΩ) P B Z hZ).mono
      (fun ω hω => ⟨sourcePositiveOriginalAEMultiplierSimple_monotone (mΩ:=mΩ) P B Z hZ ω,hω.2⟩),
    hTests,hRaw.1,hCond.1,hRaw.2,hCond.2,?_⟩
  apply tendsto_nhds_unique hRaw.2
  have he : (fun n => ∫⁻ ω, X ω*F n ω ∂P)=(fun n => ∫⁻ ω, Y ω*F n ω ∂P) := funext hTests
  change Tendsto (fun n => ∫⁻ ω, X ω*F n ω ∂P) atTop (𝓝 (∫⁻ ω, Y ω*Z ω ∂P))
  rw [he]
  exact hCond.2

end ProSto.Conditioning
