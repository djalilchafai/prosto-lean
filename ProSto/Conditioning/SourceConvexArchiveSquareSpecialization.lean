import ProSto.Conditioning.SourceConvexArchiveFiniteDecomposition
import ProSto.Conditioning.SourceConditionalVarianceSourceTheorem

/-! The finite Jensen-gap companion actually specializes to the source's
ordinary conditional variance and variance; no new square-moment contracts. -/
open MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexArchive_square_conditional_gap
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
    sourceConvexArchiveConditionalGap (mΩ:=mΩ) P B hB X (fun x => x^2)
      (hX.integrable (by norm_num)) hX.integrable_sq =
        sourceConditionalVariance (mΩ:=mΩ) P B hB X hX := rfl

theorem sourceConvexArchive_square_dispersion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) :
    sourceConvexArchiveDispersion P X (fun x => x^2)=variance X P := by
  have he : (∫ ω, (X ω)^2 ∂P)=variance X P+(∫ ω, X ω ∂P)^2 := by
    simpa only [sourceConditionalMeanSquareError,sub_zero] using
      sourceConditionalVariance_constant_error P X hX 0
  unfold sourceConvexArchiveDispersion
  linarith

end ProSto.Conditioning
