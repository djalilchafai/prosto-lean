import ProSto.Conditioning.SourceConditionalVarianceL2Geometry
import ProSto.Conditioning.SourceConditionalMultiplierSignedPullout
import ProSto.Conditioning.SourceConditionalJensenConsequences

/-! Actual conditional variance and the printed quadratic expansion636–643.
Every square/product integrability is derived from the original L² input. -/
open MeasureTheory Filter
noncomputable section
namespace ProSto.Conditioning

def sourceConditionalVariance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → ℝ) (hX : MemLp X 2 P) : Ω → ℝ :=
  sourceSignedConditionalCandidate P B hB (fun ω => (X ω)^2) hX.integrable_sq -
    fun ω => (sourceSignedConditionalCandidate P B hB X (hX.integrable (by norm_num)) ω)^2

 theorem sourceConditionalVariance_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
    Integrable (sourceConditionalVariance (mΩ:=mΩ) P B hB X hX) P := by
  letI : MeasurableSpace Ω := mΩ
  exact (sourceSignedCandidate_properties P B hB _ hX.integrable_sq).2.1.sub
    (sourceConditionalVariance_candidate_memLp P B hB X hX).integrable_sq

 theorem sourceConditionalVariance_measurable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
    Measurable[B] (sourceConditionalVariance (mΩ:=mΩ) P B hB X hX) := by
  letI : MeasurableSpace Ω := B
  exact (sourceSignedCandidate_properties P B hB _ hX.integrable_sq).1.sub
    ((sourceSignedCandidate_properties P B hB X (hX.integrable (by norm_num))).1.pow_const 2)

 theorem sourceConditionalVariance_nonnegative
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
    0 ≤ᵐ[P] sourceConditionalVariance (mΩ:=mΩ) P B hB X hX := by
  filter_upwards [sourceSignedCandidate_jensen_square_of_memLp P B hB X hX] with ω h
  exact sub_nonneg.mpr h

 theorem sourceConditionalVariance_cross_moment
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
    letI : MeasurableSpace Ω := mΩ
    let S := sourceSignedConditionalCandidate P B hB X (hX.integrable (by norm_num))
    (∫ ω, X ω*S ω ∂P) = ∫ ω, (S ω)^2 ∂P := by
  letI : MeasurableSpace Ω := mΩ
  let S := sourceSignedConditionalCandidate P B hB X (hX.integrable (by norm_num))
  have hs : MemLp S 2 P := sourceConditionalVariance_candidate_memLp P B hB X hX
  have hp := sourceSignedCandidate_multiplier_pullout P B hB X S
    (sourceSignedCandidate_properties P B hB X (hX.integrable (by norm_num))).1
    (hX.integrable (by norm_num)) (hX.integrable_mul hs)
  calc
    _ = ∫ ω, sourceSignedConditionalCandidate P B hB (fun ω => X ω*S ω)
        (hX.integrable_mul hs) ω ∂P :=
      (sourceSignedCandidate_integral P B hB _ (hX.integrable_mul hs)).symm
    _ = _ := integral_congr_ae (hp.mono fun ω h => by simpa [pow_two,S] using h)

 theorem sourceConditionalMeanSquareError_expansion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    sourceConditionalMeanSquareError P X Y =
      (∫ ω, (X ω)^2 ∂P)-2*(∫ ω, X ω*Y ω ∂P)+(∫ ω, (Y ω)^2 ∂P) := by
  have he : (fun ω => (X ω-Y ω)^2) =
      fun ω => (X ω)^2-2*(X ω*Y ω)+(Y ω)^2 := by funext ω; ring
  unfold sourceConditionalMeanSquareError
  rw [he]
  have ha := integral_add (hX.integrable_sq.sub ((hX.integrable_mul hY).const_mul 2)) hY.integrable_sq
  have hs := integral_sub hX.integrable_sq ((hX.integrable_mul hY).const_mul 2)
  have hc := integral_const_mul 2 (fun ω => X ω*Y ω) (μ:=P)
  simp only [Pi.sub_apply,Pi.mul_apply] at ha hs
  rw [ha,hs,hc]


 theorem sourceConditionalVariance_error_identity
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
    letI : MeasurableSpace Ω := mΩ
    sourceConditionalMeanSquareError P X
      (sourceSignedConditionalCandidate P B hB X (hX.integrable (by norm_num))) =
      ∫ ω, sourceConditionalVariance (mΩ:=mΩ) P B hB X hX ω ∂P := by
  letI : MeasurableSpace Ω := mΩ
  have hs := sourceConditionalVariance_candidate_memLp P B hB X hX
  rw [sourceConditionalMeanSquareError_expansion P X _ hX hs,
    sourceConditionalVariance_cross_moment P B hB X hX]
  unfold sourceConditionalVariance
  simp only [Pi.sub_apply]
  rw [integral_sub (sourceSignedCandidate_properties P B hB _ hX.integrable_sq).2.1
    hs.integrable_sq, sourceSignedCandidate_integral P B hB _ hX.integrable_sq]
  ring

end ProSto.Conditioning
