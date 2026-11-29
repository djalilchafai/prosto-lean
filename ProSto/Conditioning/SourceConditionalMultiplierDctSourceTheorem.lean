import ProSto.Conditioning.SourceConditionalMultiplierDctSimpleTests
import ProSto.Conditioning.SourceConditionalMultiplierDctIntegralLimit

/-! The complete literal signed bounded-multiplier approximation proof at
ch-conditionnement.tex529–532. Actual B-simple functions, their event/simple
identities and BOTH dominated-convergence limits are constructed from the
original L1 X and bounded B-measurable signed Z. No extraction theorem or
caller approximation/convergence/integrability contract is used. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Conditioning

 theorem sourceSignedCandidate_bounded_multiplier_simple_dct
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ)
    (hX : Integrable X P) (hZ : Measurable[B] Z) (C : ℝ) (hbound : ∀ ω, ‖Z ω‖ ≤ C) :
    ∃ F : ℕ → @SimpleFunc Ω B ℝ,
      (∀ n ω, ‖F n ω‖ ≤ max C 0) ∧
      (∀ ω, Tendsto (fun n => F n ω) atTop (𝓝 (Z ω))) ∧
      (∀ n, (∫ ω, X ω*F n ω ∂P) =
        ∫ ω, sourceSignedConditionalCandidate P B hB X hX ω*F n ω ∂P) ∧
      Tendsto (fun n => ∫ ω, X ω*F n ω ∂P) atTop (𝓝 (∫ ω, X ω*Z ω ∂P)) ∧
      Tendsto (fun n => ∫ ω, sourceSignedConditionalCandidate P B hB X hX ω*F n ω ∂P)
        atTop (𝓝 (∫ ω, sourceSignedConditionalCandidate P B hB X hX ω*Z ω ∂P)) ∧
      Integrable (fun ω => X ω*Z ω) P ∧
      Integrable (fun ω => sourceSignedConditionalCandidate P B hB X hX ω*Z ω) P ∧
      (∫ ω, X ω*Z ω ∂P) = ∫ ω, sourceSignedConditionalCandidate P B hB X hX ω*Z ω ∂P := by
  letI : MeasurableSpace Ω := mΩ
  let F := sourceBoundedMultiplierSimple B Z hZ C
  let Y := sourceSignedConditionalCandidate P B hB X hX
  have hiY : Integrable Y P := (sourceSignedCandidate_properties P B hB X hX).2.1
  have hraw := sourceBoundedMultiplierSimple_integral_limit P B hB X Z hX hZ C hbound
  have hcond := sourceBoundedMultiplierSimple_integral_limit P B hB Y Z hiY hZ C hbound
  have hs (n : ℕ) : (∫ ω, X ω*F n ω ∂P) = ∫ ω, Y ω*F n ω ∂P :=
    sourceSignedCandidate_simple_multiplier_tests P B hB X hX (F n)
  have heSeq : (fun n => ∫ ω, X ω*F n ω ∂P)=(fun n => ∫ ω, Y ω*F n ω ∂P) := funext hs
  refine ⟨F,sourceBoundedMultiplierSimple_bound B Z hZ C,
    sourceBoundedMultiplierSimple_tendsto B Z hZ C hbound,hs,hraw.2.2,hcond.2.2,hraw.1,hcond.1,?_⟩
  apply tendsto_nhds_unique hraw.2.2
  change Tendsto (fun n => ∫ ω, X ω*F n ω ∂P) atTop (𝓝 (∫ ω, Y ω*Z ω ∂P))
  rw [heSeq]
  exact hcond.2.2

 theorem sourceSignedCandidate_bounded_multiplier_approximation_via_dct
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ)
    (hX : Integrable X P) (hZ : Measurable[B] Z) (hbound : ∃ C : ℝ, ∀ ω, ‖Z ω‖ ≤ C) :
    Integrable (fun ω => X ω*Z ω) P ∧
      Integrable (fun ω => sourceSignedConditionalCandidate P B hB X hX ω*Z ω) P ∧
      (∫ ω, X ω*Z ω ∂P) = ∫ ω, sourceSignedConditionalCandidate P B hB X hX ω*Z ω ∂P := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨C,hC⟩ := hbound
  obtain ⟨F,hb,hl,hs,hr,hc,hi,hyi,he⟩ :=
    sourceSignedCandidate_bounded_multiplier_simple_dct P B hB X Z hX hZ C hC
  exact ⟨hi,hyi,he⟩

end ProSto.Conditioning
