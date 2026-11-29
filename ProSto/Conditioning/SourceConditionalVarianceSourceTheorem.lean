import ProSto.Conditioning.SourceConditionalVarianceDecomposition

/-! Complete mathematical variance paragraph623–662, with L² classes for
F/F0, actual original-space conditional variance, attained mean-square
minima, and the printed nested-subspace Pythagorean chain. -/
open MeasureTheory Filter ProbabilityTheory
noncomputable section
namespace ProSto.Conditioning

 theorem sourceConditionalVariance_trivial_subspace_iff
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Lp ℝ 2 P) :
    f ∈ lpMeas ℝ ℝ ⊥ 2 P ↔ ∃ c : ℝ, (f : Ω → ℝ) =ᵐ[P] fun _ => c := by
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  constructor
  · intro h
    obtain ⟨c,hc⟩ := eq_const_of_measurable_bot h.stronglyMeasurable_mk.measurable
    exact ⟨c,h.ae_eq_mk.trans (Eventually.of_forall fun ω => congrFun hc ω)⟩
  · rintro ⟨c,hc⟩
    exact stronglyMeasurable_const.aestronglyMeasurable.congr hc.symm

 theorem sourceConditionalVariance_trivial_subspace_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (B : MeasurableSpace Ω) :
    letI : MeasurableSpace Ω := mΩ
    lpMeas ℝ ℝ ⊥ 2 P ≤ lpMeas ℝ ℝ B 2 P := by
  letI : MeasurableSpace Ω := mΩ
  intro f hf
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    (AEStronglyMeasurable.mono bot_le (mem_lpMeas_iff_aestronglyMeasurable.mp hf))

 theorem sourceConditionalVariance_isLeast_error
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
    letI : MeasurableSpace Ω := mΩ
    IsLeast {v : ℝ | ∃ Y : Ω → ℝ, MemLp Y 2 P ∧ AEStronglyMeasurable[B] Y P ∧
      v=sourceConditionalMeanSquareError P X Y}
      (∫ ω, sourceConditionalVariance (mΩ:=mΩ) P B hB X hX ω ∂P) := by
  letI : MeasurableSpace Ω := mΩ
  let S := sourceSignedConditionalCandidate P B hB X (hX.integrable (by norm_num))
  have hs : MemLp S 2 P := sourceConditionalVariance_candidate_memLp P B hB X hX
  constructor
  · exact ⟨S,hs,(sourceSignedCandidate_properties P B hB X
      (hX.integrable (by norm_num))).1.stronglyMeasurable.aestronglyMeasurable,
      (sourceConditionalVariance_error_identity P B hB X hX).symm⟩
  · rintro v ⟨Y,hY,hYB,rfl⟩
    rw [←sourceConditionalVariance_error_identity P B hB X hX]
    exact sourceConditionalVariance_mean_square_minimizer P B hB X hX Y hY hYB

 theorem sourceConditionalVariance_expected_distance
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
    letI : MeasurableSpace Ω := mΩ
    letI : Fact (B ≤ mΩ) := ⟨hB⟩
    (∫ ω, sourceConditionalVariance (mΩ:=mΩ) P B hB X hX ω ∂P) =
      Metric.infDist (hX.toLp X) (lpMeas ℝ ℝ B 2 P)^2 := by
  letI : MeasurableSpace Ω := mΩ
  letI : Fact (B ≤ mΩ) := ⟨hB⟩
  rw [←sourceConditionalVariance_error_identity P B hB X hX,
    sourceConditionalMeanSquareError_eq_dist_sq P X _ hX
      (sourceConditionalVariance_candidate_memLp P B hB X hX),
    sourceConditionalVariance_candidate_toLp P B hB X hX,
    sourceConditionalVariance_projection_distance P B hB X hX]

 theorem sourceConditionalVariance_trivial_distance
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : MemLp X 2 P) :
    letI : MeasurableSpace Ω := mΩ
    variance X P = Metric.infDist (hX.toLp X) (lpMeas ℝ ℝ ⊥ 2 P)^2 := by
  letI : MeasurableSpace Ω := mΩ
  calc
    _ = sourceConditionalMeanSquareError P X (fun _ => ∫ ω, X ω ∂P) :=
      variance_eq_integral hX.aemeasurable
    _ = sourceConditionalMeanSquareError P X
        (sourceSignedConditionalCandidate P ⊥ bot_le X (hX.integrable (by norm_num))) :=
      (sourceConditionalMeanSquareError_congr_right P X _ _
        (sourceSignedCandidate_trivial_mean P X (hX.integrable (by norm_num)))).symm
    _ = _ := by
      rw [sourceConditionalMeanSquareError_eq_dist_sq P X _ hX
        (sourceConditionalVariance_candidate_memLp P ⊥ bot_le X hX),
        sourceConditionalVariance_candidate_toLp P ⊥ bot_le X hX,
        sourceConditionalVariance_projection_distance P ⊥ bot_le X hX]

 theorem sourceConditionalVariance_nested_distances
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
    letI : MeasurableSpace Ω := mΩ
    letI : Fact (B ≤ mΩ) := ⟨hB⟩
    let S := sourceSignedConditionalCandidate P B hB X (hX.integrable (by norm_num))
    Metric.infDist (hX.toLp X) (lpMeas ℝ ℝ ⊥ 2 P)^2 =
      Metric.infDist (hX.toLp X) (lpMeas ℝ ℝ B 2 P)^2 +
        Metric.infDist ((sourceConditionalVariance_candidate_memLp P B hB X hX).toLp S)
          (lpMeas ℝ ℝ ⊥ 2 P)^2 := by
  letI : MeasurableSpace Ω := mΩ
  letI : Fact (B ≤ mΩ) := ⟨hB⟩
  dsimp only
  rw [←sourceConditionalVariance_trivial_distance P X hX,
    ←sourceConditionalVariance_expected_distance P B hB X hX,
    ←sourceConditionalVariance_trivial_distance P _
      (sourceConditionalVariance_candidate_memLp P B hB X hX)]
  exact sourceConditionalVariance_total_variance P B hB X hX

 theorem sourceConditionalVariance_full_source
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
    letI : MeasurableSpace Ω := mΩ
    let S := sourceSignedConditionalCandidate P B hB X (hX.integrable (by norm_num))
    MemLp S 2 P ∧ Measurable[B] (sourceConditionalVariance (mΩ:=mΩ) P B hB X hX) ∧
      Integrable (sourceConditionalVariance (mΩ:=mΩ) P B hB X hX) P ∧
      0 ≤ᵐ[P] sourceConditionalVariance (mΩ:=mΩ) P B hB X hX ∧
      sourceConditionalMeanSquareError P X S = ∫ ω, sourceConditionalVariance (mΩ:=mΩ) P B hB X hX ω ∂P ∧
      variance X P = (∫ ω, sourceConditionalVariance (mΩ:=mΩ) P B hB X hX ω ∂P)+variance S P := by
  letI : MeasurableSpace Ω := mΩ
  exact ⟨sourceConditionalVariance_candidate_memLp P B hB X hX,
    sourceConditionalVariance_measurable P B hB X hX,
    sourceConditionalVariance_integrable P B hB X hX,
    sourceConditionalVariance_nonnegative P B hB X hX,
    sourceConditionalVariance_error_identity P B hB X hX,
    sourceConditionalVariance_total_variance P B hB X hX⟩

end ProSto.Conditioning
