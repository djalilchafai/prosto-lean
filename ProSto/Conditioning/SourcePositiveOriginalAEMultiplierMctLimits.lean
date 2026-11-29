import ProSto.Conditioning.SourcePositiveOriginalAEMultiplierSimple
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Actual original-Z product limits for the positive simple/MCT route.
Products with infinite values are handled by monotone suprema, including
infinity times zero; no joint continuity of extended multiplication is assumed. -/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Conditioning

theorem sourcePositiveOriginalAEMultiplier_product_tendsto {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : MeasurableSpace Ω)
    (Z : Ω → ℝ≥0∞) (hZ : AEStronglyMeasurable[B] Z P) (T : Ω → ℝ≥0∞) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n => T ω*sourcePositiveOriginalAEMultiplierSimple (mΩ:=mΩ) P B Z hZ n ω)
      atTop (𝓝 (T ω*Z ω)) := by
  filter_upwards [sourcePositiveOriginalAEMultiplierSimple_common_limit (mΩ:=mΩ) P B Z hZ]
    with ω hω
  have hs : (⨆ n, T ω*sourcePositiveOriginalAEMultiplierSimple (mΩ:=mΩ) P B Z hZ n ω)=
      T ω*Z ω := by
    rw [← ENNReal.mul_iSup,hω.2.1]
  rw [← hs]
  apply tendsto_atTop_iSup
  intro i j hij
  exact mul_le_mul_right (sourcePositiveOriginalAEMultiplierSimple_monotone (mΩ:=mΩ) P B Z hZ ω hij) (T ω)

theorem sourcePositiveOriginalAEMultiplier_lintegral_limit {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (Z : Ω → ℝ≥0∞) (hZ : AEStronglyMeasurable[B] Z P)
    (T : Ω → ℝ≥0∞) (hT : AEMeasurable[mΩ] T P) :
    AEMeasurable[mΩ] (fun ω => T ω*Z ω) P ∧
      Tendsto
        (fun n => ∫⁻ ω, T ω*sourcePositiveOriginalAEMultiplierSimple (mΩ:=mΩ) P B Z hZ n ω ∂P)
        atTop (𝓝 (∫⁻ ω, T ω*Z ω ∂P)) := by
  refine ⟨hT.mul (sourcePositiveOriginalAEMultiplier_aemeasurable (mΩ:=mΩ) P B hB Z hZ),?_⟩
  apply lintegral_tendsto_of_tendsto_of_monotone
  · intro n
    exact hT.mul ((sourcePositiveOriginalAEMultiplierSimple (mΩ:=mΩ) P B Z hZ n).measurable.mono
      hB le_rfl).aemeasurable
  · apply ae_of_all
    intro ω i j hij
    exact mul_le_mul_right (sourcePositiveOriginalAEMultiplierSimple_monotone (mΩ:=mΩ) P B Z hZ ω hij) (T ω)
  · exact sourcePositiveOriginalAEMultiplier_product_tendsto (mΩ:=mΩ) P B Z hZ T

end ProSto.Conditioning
