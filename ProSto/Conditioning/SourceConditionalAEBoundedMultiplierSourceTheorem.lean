import ProSto.Conditioning.SourceConditionalAEBoundedMultiplierDctLimit
import ProSto.Conditioning.SourceConditionalMultiplierDctSimpleTests

/-! Literal simple-function/DCT approximation528–532 on the AE bounded
and B-AE measurable source reading. The bounded B-version, simple functions,
all product domains and both integral limits for ORIGINAL Z are conclusions.
No version/approximation/limit/integrability/kernel contract is a premise. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Conditioning

def SourceAEBoundedMultiplierDctResult {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X Z : Ω → ℝ) (hX : Integrable X P) (C : ℝ) : Prop :=
  ∃ (W : Ω → ℝ) (F : ℕ → @SimpleFunc Ω B ℝ),
    Measurable[B] W ∧ (∀ ω, ‖W ω‖ ≤ max C 0) ∧
    (∀ n ω, ‖F n ω‖ ≤ max C 0) ∧
    (∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (W ω))) ∧
    (∀ᵐ ω ∂P, W ω=Z ω ∧ Tendsto (fun n => F n ω) atTop (𝓝 (Z ω))) ∧
    (∀ n, Integrable (fun ω => X ω*F n ω) P ∧
      Integrable (fun ω => sourceSignedConditionalCandidate P B hB X hX ω*F n ω) P ∧
      (∫ ω, X ω*F n ω ∂P)=∫ ω, sourceSignedConditionalCandidate P B hB X hX ω*F n ω ∂P) ∧
    Tendsto (fun n => ∫ ω, X ω*F n ω ∂P) atTop (𝓝 (∫ ω, X ω*Z ω ∂P)) ∧
    Tendsto (fun n => ∫ ω, sourceSignedConditionalCandidate P B hB X hX ω*F n ω ∂P)
      atTop (𝓝 (∫ ω, sourceSignedConditionalCandidate P B hB X hX ω*Z ω ∂P)) ∧
    Integrable (fun ω => X ω*Z ω) P ∧
    Integrable (fun ω => sourceSignedConditionalCandidate P B hB X hX ω*Z ω) P ∧
    (∫ ω, X ω*Z ω ∂P)=∫ ω, sourceSignedConditionalCandidate P B hB X hX ω*Z ω ∂P

 theorem sourceSignedCandidate_aebounded_multiplier_simple_dct
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ)
    (hX : Integrable X P) (hZ : AEStronglyMeasurable[B] Z P)
    (C : ℝ) (hbound : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ C) :
    SourceAEBoundedMultiplierDctResult (mΩ:=mΩ) P B hB X Z hX C := by
  letI : MeasurableSpace Ω := mΩ
  let W := sourceAEBoundedMultiplierVersion (mΩ:=mΩ) P B Z hZ C
  let F := sourceAEBoundedMultiplierSimple (mΩ:=mΩ) P B Z hZ C
  let Y := sourceSignedConditionalCandidate P B hB X hX
  have hiY : Integrable Y P := (sourceSignedCandidate_properties P B hB X hX).2.1
  have hraw := sourceAEBoundedMultiplierSimple_integral_limit P B hB X Z hX hZ C hbound
  have hcond := sourceAEBoundedMultiplierSimple_integral_limit P B hB Y Z hiY hZ C hbound
  have hs (n : ℕ) : (∫ ω, X ω*F n ω ∂P)=(∫ ω, Y ω*F n ω ∂P) :=
    sourceSignedCandidate_simple_multiplier_tests P B hB X hX (F n)
  have heSeq : (fun n => ∫ ω, X ω*F n ω ∂P)=(fun n => ∫ ω, Y ω*F n ω ∂P) := funext hs
  refine ⟨W,F,sourceAEBoundedMultiplierVersion_measurable P B Z hZ C,
    sourceAEBoundedMultiplierVersion_bound P B Z hZ C,
    sourceAEBoundedMultiplierSimple_bound P B Z hZ C,
    sourceAEBoundedMultiplierSimple_tendsto_version P B Z hZ C,
    sourceAEBoundedMultiplierSimple_common_limit P B Z hZ C hbound,
    fun n => ⟨hraw.2.1 n,hcond.2.1 n,hs n⟩,hraw.2.2,hcond.2.2,hraw.1,hcond.1,?_⟩
  apply tendsto_nhds_unique hraw.2.2
  change Tendsto (fun n => ∫ ω, X ω*F n ω ∂P) atTop (𝓝 (∫ ω, Y ω*Z ω ∂P))
  rw [heSeq]
  exact hcond.2.2

 theorem sourceSignedCandidate_aebounded_multiplier_approximation_ae
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ)
    (hX : Integrable X P) (hZ : AEStronglyMeasurable[B] Z P)
    (hbound : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖Z ω‖ ≤ C) :
    ∃ C : ℝ, SourceAEBoundedMultiplierDctResult (mΩ:=mΩ) P B hB X Z hX C := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨C,hC⟩ := hbound
  exact ⟨C,sourceSignedCandidate_aebounded_multiplier_simple_dct P B hB X Z hX hZ C hC⟩

 theorem sourceSignedCandidate_aebounded_multiplier_approximation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ)
    (hX : Integrable X P) (hZ : Measurable[B] Z)
    (hbound : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖Z ω‖ ≤ C) :
    ∃ C : ℝ, SourceAEBoundedMultiplierDctResult (mΩ:=mΩ) P B hB X Z hX C := by
  letI : MeasurableSpace Ω := mΩ
  have hz : AEStronglyMeasurable[B] Z P := by
    letI : MeasurableSpace Ω := B
    exact hZ.stronglyMeasurable.aestronglyMeasurable
  exact sourceSignedCandidate_aebounded_multiplier_approximation_ae P B hB X Z hX hz hbound

 theorem sourceSignedCandidate_memLp_top_multiplier_simple_dct
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ)
    (hX : Integrable X P) (hZ : AEStronglyMeasurable[B] Z P) (hZi : MemLp Z ⊤ P) :
    ∃ C : ℝ, SourceAEBoundedMultiplierDctResult (mΩ:=mΩ) P B hB X Z hX C := by
  letI : MeasurableSpace Ω := mΩ
  exact sourceSignedCandidate_aebounded_multiplier_approximation_ae P B hB X Z hX hZ
    ((sourceAEBoundedMultiplier_iff_memLp_top P B hB Z hZ).mpr hZi)

end ProSto.Conditioning
