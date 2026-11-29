import ProSto.Conditioning.SourceConditionalNoiseFunctionalBoundedSource
import ProSto.Conditioning.SourceConditionalNoiseFunctionalPositiveAverages
import ProSto.Conditioning.ConditionalExpectationSourceTheorem

/-! Full positive original-source noise identity via the archived functional
monotone-class route: the bounded functional theorem is applied to actual
truncations, and the actual source positive construction and ordinary row
MCT give the unrestricted result. No finite-mean assumption is added. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceNoiseFunctional_positive_source
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ≥0∞) (hf : Measurable f) :
    letI : MeasurableSpace Ω := mΩ
    sourcePositiveConditionalCandidate P B hB (fun ω => f (X ω,Y ω))
      (hf.comp (hX.prodMk (hY.mono hB le_rfl))) =ᵐ[P]
      fun ω => sourceConditionalNoisePositiveAverage P X f (Y ω) := by
  letI : MeasurableSpace Ω := mΩ
  let Z := fun ω => f (X ω,Y ω)
  have hz : Measurable Z := hf.comp (hX.prodMk (hY.mono hB le_rfl))
  have hp (n : ℕ) :
      sourceL2ConditionalProjection P B hB (sourcePositiveTruncation Z n)
        (sourcePositiveTruncation_memLp P Z hz n) =ᵐ[P]
      fun ω => sourceConditionalNoiseSignedAverage P X (sourcePositiveTruncation f n) (Y ω) := by
    have hc := sourceNoiseFunctional_bounded_source P B hB X Y hX hY hIndep _
      (sourceNoiseFunctional_clip_measurable f hf n) n (sourceNoiseFunctional_clip_bound f n)
    exact (sourceSignedCandidate_ae_eq_L2Projection P B hB _ (sourcePositiveTruncation_memLp P Z hz n)).symm.trans hc
  filter_upwards [ae_all_iff.mpr hp] with ω hω
  change (⨆ n, ENNReal.ofReal (sourceL2ConditionalProjection P B hB (sourcePositiveTruncation Z n)
    (sourcePositiveTruncation_memLp P Z hz n) ω))=sourceConditionalNoisePositiveAverage P X f (Y ω)
  rw [←sourceNoiseFunctional_positive_average_iSup P X hX f hf (Y ω)]
  exact iSup_congr fun n => congrArg ENNReal.ofReal (hω n)

end ProSto.Conditioning
