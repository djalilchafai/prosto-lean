import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Actual essential suprema of kernel fibers. The threshold representation
and parameter measurability are derived, without a supplied measurable
conditional-envelope or law contract. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

lemma sourceEssentialSupremum_le_iff_tail_zero {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (f : E → ℝ≥0∞) (a : ℝ≥0∞) :
    essSup f μ ≤ a ↔ μ {x | a < f x}=0 := by
  constructor
  · intro ha
    have h : ∀ᵐ x ∂μ, f x ≤ a := (ae_le_essSup (f := f) (μ := μ)).mono fun x hx => hx.trans ha
    simpa only [ae_iff,not_le] using h
  · intro ha
    apply essSup_le_of_ae_le a
    change ∀ᵐ x ∂μ, f x ≤ a
    exact ae_iff.mpr (by simpa only [not_le] using ha)

def sourceKernelEssentialSupremum {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (K : Kernel F E) (f : E → ℝ≥0∞) (y : F) : ℝ≥0∞ := essSup f (K y)

theorem sourceKernelEssentialSupremum_measurable
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (K : Kernel F E) (f : E → ℝ≥0∞) (hf : Measurable f) :
    Measurable (sourceKernelEssentialSupremum K f) := by
  apply measurable_of_Ioi
  intro a
  have he : (sourceKernelEssentialSupremum K f) ⁻¹' Ioi a =
      {y | K y {x | a < f x} ≠ 0} := by
    ext y
    change a < essSup f (K y) ↔ _
    rw [lt_iff_not_ge,sourceEssentialSupremum_le_iff_tail_zero]
    rfl
  rw [he]
  exact (measurableSet_eq_fun (K.measurable_coe (measurableSet_lt measurable_const hf)) measurable_const).compl

theorem sourceKernelEssentialSupremum_representation
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (K : Kernel F E) (f : E → ℝ≥0∞) (y : F) :
    sourceKernelEssentialSupremum K f y = sInf {a : ℝ≥0∞ | K y {x | a < f x}=0} :=
  essSup_eq_sInf (K y) f

end ProSto.Conditioning
