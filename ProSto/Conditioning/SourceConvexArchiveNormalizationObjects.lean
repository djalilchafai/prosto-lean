import ProSto.Conditioning.SourceConvexArchiveNormalizationConditionalBalance

/-! Actual normalization objects for arbitrary affine minorants, rather
than the single internally chosen support of the accepted extended packet. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def sourceConvexArchiveAffineRemainder (φ : ℝ → ℝ) (a b x : ℝ) : ℝ := φ x-(a*x+b)

theorem sourceConvexNormalization_nonnegative (φ : ℝ → ℝ) (a b : ℝ)
    (hl : ∀ x, a*x+b ≤ φ x) (x : ℝ) : 0 ≤ sourceConvexArchiveAffineRemainder φ a b x :=
  sub_nonneg.mpr (hl x)

theorem sourceConvexNormalization_continuous (φ : ℝ → ℝ)
    (hφ : ConvexOn ℝ univ φ) (a b : ℝ) : Continuous (sourceConvexArchiveAffineRemainder φ a b) :=
  (continuousOn_univ.mp (hφ.continuousOn isOpen_univ)).sub
    ((continuous_const.mul continuous_id).add continuous_const)

theorem sourceConvexNormalization_input_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) (a b : ℝ) :
    AEMeasurable (fun ω => ENNReal.ofReal (sourceConvexArchiveAffineRemainder φ a b (X ω))) P :=
  ENNReal.measurable_ofReal.comp_aemeasurable
    ((sourceConvexNormalization_continuous φ hφ a b).measurable.comp_aemeasurable hi.aemeasurable)

def sourceConvexArchiveAffineConditionalGap
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) (a b : ℝ) : Ω → ℝ≥0∞ :=
  letI : MeasurableSpace Ω := mΩ
  fun ω => sourcePositiveConditionalAECandidate P B hB
    (fun ω => ENNReal.ofReal (sourceConvexArchiveAffineRemainder φ a b (X ω)))
    (sourceConvexNormalization_input_aemeasurable P X hi φ hφ a b) ω-
      ENNReal.ofReal (sourceConvexArchiveAffineRemainder φ a b (sourceSignedConditionalCandidate P B hB X hi ω))

theorem sourceConvexNormalization_gap_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) (a b : ℝ) :
    Measurable[B] (sourceConvexArchiveAffineConditionalGap (mΩ:=mΩ) P B hB X hi φ hφ a b) := by
  letI : MeasurableSpace Ω := mΩ
  have hm := sourcePositiveCandidate_measurable P B hB _
    (sourceConvexNormalization_input_aemeasurable P X hi φ hφ a b).measurable_mk
  exact hm.sub (ENNReal.measurable_ofReal.comp
    ((sourceConvexNormalization_continuous φ hφ a b).measurable.comp
      (sourceSignedCandidate_properties P B hB X hi).1))

def sourceConvexArchiveAffineDispersion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (φ : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  (∫⁻ ω, ENNReal.ofReal (sourceConvexArchiveAffineRemainder φ a b (X ω)) ∂P)-
    ENNReal.ofReal (sourceConvexArchiveAffineRemainder φ a b (∫ ω,X ω ∂P))

theorem sourceConvexNormalization_difference_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hi : Integrable X P) (φ : ℝ → ℝ) (a b c d : ℝ) :
    Integrable (fun ω => sourceConvexArchiveAffineRemainder φ a b (X ω)-
      sourceConvexArchiveAffineRemainder φ c d (X ω)) P := by
  have he : (fun ω => sourceConvexArchiveAffineRemainder φ a b (X ω)-
      sourceConvexArchiveAffineRemainder φ c d (X ω))=fun ω => (c-a)*X ω+(d-b) := by
    funext ω
    unfold sourceConvexArchiveAffineRemainder
    ring
  rw [he]
  exact (hi.const_mul _).add (integrable_const _)

end ProSto.Conditioning
