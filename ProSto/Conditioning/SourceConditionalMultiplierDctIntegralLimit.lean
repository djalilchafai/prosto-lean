import ProSto.Conditioning.SourceConditionalMultiplierDctSimpleSequence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual DCT passage for the constructed signed simple multipliers.
The dominating function is |X| times the derived common bound, and all
input/output products are proved integrable from X L1 and bounded Z. -/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceBoundedMultiplierSimple_integral_limit
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X Z : Ω → ℝ)
    (hX : Integrable X P) (hZ : Measurable[B] Z) (C : ℝ) (hbound : ∀ ω, ‖Z ω‖ ≤ C) :
    Integrable (fun ω => X ω*Z ω) P ∧
      (∀ n, Integrable (fun ω => X ω*sourceBoundedMultiplierSimple B Z hZ C n ω) P) ∧
      Tendsto (fun n => ∫ ω, X ω*sourceBoundedMultiplierSimple B Z hZ C n ω ∂P)
        atTop (𝓝 (∫ ω, X ω*Z ω ∂P)) := by
  letI : MeasurableSpace Ω := mΩ
  have hz : MemLp Z ∞ P := memLp_top_of_bound (hZ.mono hB le_rfl).aestronglyMeasurable C
    (Eventually.of_forall hbound)
  have hi : Integrable (fun ω => X ω*Z ω) P := hX.mul_of_top_left hz
  refine ⟨hi,fun n => sourceSimpleMultiplier_product_integrable P B hB X hX _,?_⟩
  apply tendsto_integral_of_dominated_convergence (fun ω => ‖X ω‖*max C 0)
  · intro n
    have hm : Measurable[B] (fun ω => sourceBoundedMultiplierSimple B Z hZ C n ω) := by
      letI : MeasurableSpace Ω := B
      exact (sourceBoundedMultiplierSimple B Z hZ C n).measurable
    exact hX.aestronglyMeasurable.mul (hm.mono hB le_rfl).aestronglyMeasurable
  · exact hX.norm.mul_const _
  · intro n
    filter_upwards with ω
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (sourceBoundedMultiplierSimple_bound B Z hZ C n ω) (norm_nonneg _)
  · exact Eventually.of_forall fun ω => tendsto_const_nhds.mul
      (sourceBoundedMultiplierSimple_tendsto B Z hZ C hbound ω)

end ProSto.Conditioning
