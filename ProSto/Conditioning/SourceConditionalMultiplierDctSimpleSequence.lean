import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Actual bounded signed B-simple approximants for the printed dominated-
convergence proof529–532. The range bound and pointwise limit are derived
from bounded measurability; no approximation sequence is supplied by a caller. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace ProSto.Conditioning

def sourceBoundedMultiplierSimple {Ω : Type*} (B : MeasurableSpace Ω)
    (Z : Ω → ℝ) (hZ : Measurable[B] Z) (C : ℝ) (n : ℕ) : @SimpleFunc Ω B ℝ := by
  letI : MeasurableSpace Ω := B
  exact SimpleFunc.approxOn Z hZ {r : ℝ | ‖r‖ ≤ max C 0} 0
    (by simp only [mem_setOf_eq,norm_zero]; exact le_max_right _ _) n

 theorem sourceBoundedMultiplierSimple_bound {Ω : Type*} (B : MeasurableSpace Ω)
    (Z : Ω → ℝ) (hZ : Measurable[B] Z) (C : ℝ) (n : ℕ) (ω : Ω) :
    ‖sourceBoundedMultiplierSimple B Z hZ C n ω‖ ≤ max C 0 := by
  letI : MeasurableSpace Ω := B
  have h0 : (0:ℝ) ∈ {r : ℝ | ‖r‖ ≤ max C 0} := by simpa using le_max_right C 0
  exact SimpleFunc.approxOn_mem hZ h0 n ω

 theorem sourceBoundedMultiplierSimple_tendsto {Ω : Type*} (B : MeasurableSpace Ω)
    (Z : Ω → ℝ) (hZ : Measurable[B] Z) (C : ℝ) (hbound : ∀ ω, ‖Z ω‖ ≤ C) (ω : Ω) :
    Tendsto (fun n => sourceBoundedMultiplierSimple B Z hZ C n ω) atTop (𝓝 (Z ω)) := by
  letI : MeasurableSpace Ω := B
  have h0 : (0:ℝ) ∈ {r : ℝ | ‖r‖ ≤ max C 0} := by simpa using le_max_right C 0
  exact SimpleFunc.tendsto_approxOn hZ h0 (subset_closure ((hbound ω).trans (le_max_left _ _)))

 theorem sourceSimpleMultiplier_product_integrable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → ℝ) (hX : Integrable X P) (F : @SimpleFunc Ω B ℝ) :
    Integrable (fun ω => X ω*F ω) P := by
  letI : MeasurableSpace Ω := mΩ
  have hbf : ∃ C : ℝ, ∀ ω, ‖F ω‖ ≤ C := by
    letI : MeasurableSpace Ω := B
    exact F.exists_forall_norm_le
  have hmf : Measurable[B] (fun ω => F ω) := by
    letI : MeasurableSpace Ω := B
    exact F.measurable
  obtain ⟨C,hC⟩ := hbf
  have hf : MemLp (fun ω => F ω) ⊤ P := memLp_top_of_bound
    (hmf.mono hB le_rfl).aestronglyMeasurable C (Eventually.of_forall hC)
  exact hX.mul_of_top_left hf

end ProSto.Conditioning
