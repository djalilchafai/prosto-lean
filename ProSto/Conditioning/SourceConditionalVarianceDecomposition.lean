import ProSto.Conditioning.SourceConditionalVarianceMoments
import ProSto.Conditioning.SourceConditionalIndependentMean
import Mathlib.Probability.Moments.Variance

/-! The printed constant-subspace minimization and total variance645–662,
including actual Hilbert Pythagoras and the original conditional candidate. -/
open MeasureTheory Filter ProbabilityTheory
noncomputable section
namespace ProSto.Conditioning

 theorem sourceConditionalMeanSquareError_congr_right
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y Z : Ω → ℝ) (he : Y =ᵐ[P] Z) :
    sourceConditionalMeanSquareError P X Y = sourceConditionalMeanSquareError P X Z :=
  integral_congr_ae (he.mono fun ω h => congrArg (fun y : ℝ => (X ω-y)^2) h)

 theorem sourceConditionalMeanSquareError_congr_left
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y Z : Ω → ℝ) (he : X =ᵐ[P] Y) :
    sourceConditionalMeanSquareError P X Z = sourceConditionalMeanSquareError P Y Z :=
  integral_congr_ae (he.mono fun ω h => congrArg (fun x : ℝ => (x-Z ω)^2) h)

 theorem sourceConditionalVariance_constant_error
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) (c : ℝ) :
    sourceConditionalMeanSquareError P X (fun _ => c) =
      variance X P + ((∫ ω, X ω ∂P)-c)^2 := by
  have hp := sourceConditionalVariance_pythagoras P ⊥ bot_le X hX
    (fun _ => c) (memLp_const c) stronglyMeasurable_const.aestronglyMeasurable
  dsimp only at hp
  rw [sourceConditionalMeanSquareError_congr_right P X _ _
    (sourceSignedCandidate_trivial_mean P X (hX.integrable (by norm_num))),
    sourceConditionalMeanSquareError_congr_left P _ _ (fun _ => c)
      (sourceSignedCandidate_trivial_mean P X (hX.integrable (by norm_num)))] at hp
  rw [variance_eq_integral hX.aemeasurable]
  simpa only [sourceConditionalMeanSquareError,integral_const,probReal_univ,one_smul] using hp

 theorem sourceConditionalVariance_constant_minimum
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) :
    (∀ c : ℝ, variance X P ≤ sourceConditionalMeanSquareError P X (fun _ => c)) ∧
      (∀ c : ℝ, sourceConditionalMeanSquareError P X (fun _ => c)=variance X P ↔
        c=∫ ω, X ω ∂P) := by
  constructor
  · intro c
    rw [sourceConditionalVariance_constant_error P X hX c]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro c
    rw [sourceConditionalVariance_constant_error P X hX c]
    constructor
    · intro h
      have hz : ((∫ ω, X ω ∂P)-c)^2=0 := by linarith
      have hh := (sq_eq_zero_iff.mp hz)
      linarith
    · intro h; simp [h]

 theorem sourceConditionalVariance_total_variance
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
    letI : MeasurableSpace Ω := mΩ
    variance X P = (∫ ω, sourceConditionalVariance (mΩ:=mΩ) P B hB X hX ω ∂P) +
      variance (sourceSignedConditionalCandidate P B hB X (hX.integrable (by norm_num))) P := by
  letI : MeasurableSpace Ω := mΩ
  have hp := sourceConditionalVariance_pythagoras P B hB X hX
    (fun _ => ∫ ω, X ω ∂P) (memLp_const _) stronglyMeasurable_const.aestronglyMeasurable
  dsimp only at hp
  have hs := sourceConditionalVariance_candidate_memLp P B hB X hX
  rw [sourceConditionalVariance_error_identity P B hB X hX] at hp
  rw [variance_eq_integral hX.aemeasurable,variance_eq_integral hs.aemeasurable,
    sourceSignedCandidate_integral P B hB X (hX.integrable (by norm_num))]
  exact hp

end ProSto.Conditioning
