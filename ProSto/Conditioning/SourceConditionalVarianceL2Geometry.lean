import ProSto.Conditioning.ConditionalExpectationSourceTheorem

/-! Source variance paragraph623–659: actual mean-square errors and Hilbert
geometry on the closed B-measurable L² subspace, without raw measurability
or completeness assumptions on the original L² inputs. -/
open MeasureTheory Filter
open scoped RealInnerProductSpace
noncomputable section
namespace ProSto.Conditioning

def sourceConditionalMeanSquareError {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : Ω → ℝ) : ℝ := ∫ ω, (X ω-Y ω)^2 ∂P

 theorem sourceConditionalMeanSquareError_eq_dist_sq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    sourceConditionalMeanSquareError P X Y = dist (hX.toLp X) (hY.toLp Y)^2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hX.toLp X) (hY.toLp Y),hX.coeFn_toLp,hY.coeFn_toLp]
    with ω hs hx hy
  simp only [hs,Pi.sub_apply,hx,hy,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

 theorem sourceConditionalVariance_projection_distance
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
    letI : MeasurableSpace Ω := mΩ
    letI : Fact (B ≤ mΩ) := ⟨hB⟩
    dist (hX.toLp X) (condExpL2 ℝ ℝ hB (hX.toLp X)) =
      Metric.infDist (hX.toLp X) (lpMeas ℝ ℝ B 2 P) := by
  letI : MeasurableSpace Ω := mΩ
  letI : Fact (B ≤ mΩ) := ⟨hB⟩
  exact (lpMeas ℝ ℝ B 2 P).dist_starProjection_eq_infDist _

 theorem sourceConditionalVariance_candidate_memLp
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
    MemLp (sourceSignedConditionalCandidate P B hB X
      (memLp_one_iff_integrable.mp (hX.mono_exponent one_le_two))) 2 P := by
  letI : MeasurableSpace Ω := mΩ
  exact (sourceL2Projection_memLp_and_integrable P B hB X hX).1.ae_eq
    (sourceSignedCandidate_ae_eq_L2Projection P B hB X hX).symm

 theorem sourceConditionalVariance_candidate_toLp
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
    letI : MeasurableSpace Ω := mΩ
    let S := sourceSignedConditionalCandidate P B hB X
      (memLp_one_iff_integrable.mp (hX.mono_exponent one_le_two))
    (sourceConditionalVariance_candidate_memLp P B hB X hX).toLp S =
      condExpL2 ℝ ℝ hB (hX.toLp X) := by
  letI : MeasurableSpace Ω := mΩ
  apply Lp.ext
  exact (sourceConditionalVariance_candidate_memLp P B hB X hX).coeFn_toLp.trans
    ((sourceSignedCandidate_ae_eq_L2Projection P B hB X hX).trans
      (sourceL2Projection_raw_ae_eq P B hB X hX).symm)

 theorem sourceConditionalVariance_mean_square_minimizer
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P)
    (Y : Ω → ℝ) (hY : MemLp Y 2 P) (hYB : AEStronglyMeasurable[B] Y P) :
    letI : MeasurableSpace Ω := mΩ
    sourceConditionalMeanSquareError P X
      (sourceSignedConditionalCandidate P B hB X
        (memLp_one_iff_integrable.mp (hX.mono_exponent one_le_two))) ≤
      sourceConditionalMeanSquareError P X Y := by
  letI : MeasurableSpace Ω := mΩ
  letI : Fact (B ≤ mΩ) := ⟨hB⟩
  rw [sourceConditionalMeanSquareError_eq_dist_sq P X _ hX
      (sourceConditionalVariance_candidate_memLp P B hB X hX),
    sourceConditionalVariance_candidate_toLp P B hB X hX,
    sourceConditionalMeanSquareError_eq_dist_sq P X Y hX hY,
    sourceConditionalVariance_projection_distance P B hB X hX]
  have hm : hY.toLp Y ∈ lpMeas ℝ ℝ B 2 P :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr (hYB.congr hY.coeFn_toLp.symm)
  exact pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hm) 2

 theorem sourceConditionalVariance_pythagoras
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P)
    (Y : Ω → ℝ) (hY : MemLp Y 2 P) (hYB : AEStronglyMeasurable[B] Y P) :
    letI : MeasurableSpace Ω := mΩ
    let S := sourceSignedConditionalCandidate P B hB X (hX.integrable (by norm_num))
    sourceConditionalMeanSquareError P X Y = sourceConditionalMeanSquareError P X S +
      sourceConditionalMeanSquareError P S Y := by
  letI : MeasurableSpace Ω := mΩ
  letI : Fact (B ≤ mΩ) := ⟨hB⟩
  dsimp only
  have hs := sourceConditionalVariance_candidate_memLp P B hB X hX
  rw [sourceConditionalMeanSquareError_eq_dist_sq P X Y hX hY,
    sourceConditionalMeanSquareError_eq_dist_sq P X _ hX hs,
    sourceConditionalMeanSquareError_eq_dist_sq P _ Y hs hY,
    sourceConditionalVariance_candidate_toLp P B hB X hX]
  simp only [dist_eq_norm]
  let K := lpMeas ℝ ℝ B 2 P
  let x := hX.toLp X
  let y := hY.toLp Y
  have hy : y ∈ K := mem_lpMeas_iff_aestronglyMeasurable.mpr
    (hYB.congr hY.coeFn_toLp.symm)
  have hp : K.starProjection x ∈ K := (K.orthogonalProjectionOnto x).property
  have ho := K.starProjection_inner_eq_zero x (K.starProjection x-y) (K.sub_mem hp hy)
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (x-K.starProjection x) (K.starProjection x-y) ho
  have hproj : K.starProjection x = ((condExpL2 ℝ ℝ hB x) : Lp ℝ 2 P) := rfl
  rw [hproj] at he
  simpa only [sub_add_sub_cancel,pow_two] using he

end ProSto.Conditioning
