import ProSto.Conditioning.SourceConditionalAEBoundedMultiplierSimple
import ProSto.Conditioning.SourceConditionalMultiplierDctIntegralLimit

/-! Both the actual integral and product integrability concern ORIGINAL Z,
not only its bounded version. The accepted raw simple/DCT construction is
applied to the derived bounded B-version and transported by actual AE equality. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Conditioning

 theorem sourceAEBoundedMultiplierSimple_integral_limit
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ)
    (hX : Integrable X P) (hZ : AEStronglyMeasurable[B] Z P)
    (C : ℝ) (hbound : ∀ᵐ ω ∂P, ‖Z ω‖ ≤ C) :
    Integrable (fun ω => X ω*Z ω) P ∧
      (∀ n, Integrable (fun ω => X ω*sourceAEBoundedMultiplierSimple (mΩ:=mΩ) P B Z hZ C n ω) P) ∧
      Tendsto (fun n => ∫ ω, X ω*sourceAEBoundedMultiplierSimple (mΩ:=mΩ) P B Z hZ C n ω ∂P)
        atTop (𝓝 (∫ ω, X ω*Z ω ∂P)) := by
  letI : MeasurableSpace Ω := mΩ
  let W := sourceAEBoundedMultiplierVersion (mΩ:=mΩ) P B Z hZ C
  have hmW := sourceAEBoundedMultiplierVersion_measurable (mΩ:=mΩ) P B Z hZ C
  have hw := sourceAEBoundedMultiplierVersion_ae_eq (mΩ:=mΩ) P B Z hZ C hbound
  have hh := sourceBoundedMultiplierSimple_integral_limit P B hB X W hX hmW (max C 0)
    (sourceAEBoundedMultiplierVersion_bound (mΩ:=mΩ) P B Z hZ C)
  have he : (fun ω => X ω*W ω) =ᵐ[P] fun ω => X ω*Z ω :=
    hw.mono fun ω h => congrArg (fun z : ℝ => X ω*z) h
  refine ⟨hh.1.congr he,hh.2.1,?_⟩
  have hl := hh.2.2
  rw [integral_congr_ae he] at hl
  exact hl

end ProSto.Conditioning
