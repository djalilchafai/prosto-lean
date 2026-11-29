import ProSto.Conditioning.SourceConvexArchiveExtendedNormalization
import ProSto.Conditioning.SourceConvexArchiveExtendedUnconditional

/-! Actual extended Jensen dispersion and conditional gap using a derived
nonnegative affine-support remainder. Only the original input is L1; no
integrability of phi(X) is required. This is the labelled Jensen-gap reading
of archive663–664, not a convex translation-loss minimization claim. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def sourceConvexArchiveExtendedDispersion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) : ℝ≥0∞ :=
  (∫⁻ ω, ENNReal.ofReal (sourceConvexExtendedRemainder φ hφ (X ω)) ∂P)-
    ENNReal.ofReal (sourceConvexExtendedRemainder φ hφ (∫ ω,X ω ∂P))

theorem sourceConvexExtended_input_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (hi : Integrable X P) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    AEMeasurable (fun ω => ENNReal.ofReal (sourceConvexExtendedRemainder φ hφ (X ω))) P :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    ((sourceConvexExtended_remainder_continuous φ hφ).measurable.comp_aemeasurable hi.aemeasurable)

def sourceConvexArchiveExtendedConditionalGap
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) : Ω → ℝ≥0∞ :=
  letI : MeasurableSpace Ω := mΩ
  fun ω => sourcePositiveConditionalAECandidate (mΩ:=mΩ) P B hB
    (fun ω => ENNReal.ofReal (sourceConvexExtendedRemainder φ hφ (X ω)))
    (sourceConvexExtended_input_aemeasurable P X hi φ hφ) ω-
      ENNReal.ofReal (sourceConvexExtendedRemainder φ hφ (sourceSignedConditionalCandidate P B hB X hi ω))

theorem sourceConvexExtended_conditional_gap_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    Measurable[B] (sourceConvexArchiveExtendedConditionalGap (mΩ:=mΩ) P B hB X hi φ hφ) := by
  letI : MeasurableSpace Ω := mΩ
  have hm := sourcePositiveCandidate_measurable P B hB _
    (sourceConvexExtended_input_aemeasurable P X hi φ hφ).measurable_mk
  exact hm.sub (ENNReal.measurable_ofReal.comp
    ((sourceConvexExtended_remainder_continuous φ hφ).measurable.comp
      (sourceSignedCandidate_properties P B hB X hi).1))

end ProSto.Conditioning
