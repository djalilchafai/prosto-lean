import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Source Hilbert construction of conditional expectation

Source: `ch-conditionnement.tex:espcon`, construction lines 296–327. The
candidate is an actual B-measurable representative of the orthogonal
projection onto `lpMeas ℝ ℝ B 2 μ`. Mathlib's `condExpL2` is definitionally
that projection, not an RN conditional expectation. Orthogonality against
indicator L² classes gives the event tests. Positivity is proved by the
source event-integral sign argument on the B-event {Y≤0}.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProSto.Conditioning

/-- A genuinely B-measurable representative of the source orthogonal
projection; the subtribu need not be complete. -/
noncomputable def sourceL2ConditionalProjection
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → ℝ) (hX : MemLp X 2 μ) : Ω → ℝ :=
  (aestronglyMeasurable_condExpL2 hB (hX.toLp X)).mk
    (condExpL2 ℝ ℝ hB (hX.toLp X))

/-- The candidate is exactly measurable for B, not only on its completion. -/
theorem sourceL2Projection_stronglyMeasurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 μ) :
    StronglyMeasurable[B] (sourceL2ConditionalProjection μ B hB X hX) :=
  (aestronglyMeasurable_condExpL2 hB (hX.toLp X)).stronglyMeasurable_mk

/-- The raw Hilbert projection and the chosen B-measurable representative
agree AE. This exposes the candidate's geometric construction. -/
theorem sourceL2Projection_raw_ae_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 μ) :
    (condExpL2 ℝ ℝ hB (hX.toLp X) : Ω → ℝ) =ᵐ[μ]
      sourceL2ConditionalProjection μ B hB X hX :=
  (aestronglyMeasurable_condExpL2 hB (hX.toLp X)).ae_eq_mk

/-- The projected candidate belongs to L² and is integrable on a probability
space. Both follow from the Hilbert projection, not an existence wrapper. -/
theorem sourceL2Projection_memLp_and_integrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 μ) :
    MemLp (sourceL2ConditionalProjection μ B hB X hX) 2 μ ∧
      Integrable (sourceL2ConditionalProjection μ B hB X hX) μ := by
  have hMem := (Lp.memLp (condExpL2 ℝ ℝ hB (hX.toLp X) : Lp ℝ 2 μ)).ae_eq
    (sourceL2Projection_raw_ae_eq μ B hB X hX)
  exact ⟨hMem, memLp_one_iff_integrable.mp (hMem.mono_exponent one_le_two)⟩

/-- Orthogonality against the indicator of A gives exactly the source
approximation test for each B-event. -/
theorem sourceL2Projection_setIntegral_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 μ)
    (A : Set Ω) (hA : MeasurableSet[B] A) :
    ∫ ω in A, sourceL2ConditionalProjection μ B hB X hX ω ∂μ = ∫ ω in A, X ω ∂μ := by
  calc
    _ = ∫ ω in A, (condExpL2 ℝ ℝ hB (hX.toLp X) : Ω → ℝ) ω ∂μ := by
      apply setIntegral_congr_ae (hB A hA)
      filter_upwards [sourceL2Projection_raw_ae_eq μ B hB X hX] with ω hω _ using hω.symm
    _ = ∫ ω in A, (hX.toLp X : Ω → ℝ) ω ∂μ :=
      integral_condExpL2_eq_of_fin_meas_real (hX.toLp X) hA (measure_ne_top _ _)
    _ = ∫ ω in A, X ω ∂μ := by
      apply setIntegral_congr_ae (hB A hA)
      filter_upwards [hX.coeFn_toLp] with ω hω _ using hω

/-- Source positivity step: test exactly the B-event {Y≤0}, deduce zero
integral there, and conclude the nonnegative indicator (−Y)1_{Y≤0} is zero AE. -/
theorem sourceL2Projection_nonneg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 μ)
    (hPos : 0 ≤ᵐ[μ] X) : 0 ≤ᵐ[μ] sourceL2ConditionalProjection μ B hB X hX := by
  let : MeasurableSpace Ω := mΩ
  let Y := sourceL2ConditionalProjection μ B hB X hX
  let A : Set Ω := {ω | Y ω ≤ 0}
  have hStrong := sourceL2Projection_stronglyMeasurable μ B hB X hX
  have hInt := (sourceL2Projection_memLp_and_integrable μ B hB X hX).2
  have hAB : MeasurableSet[B] A := measurableSet_le hStrong.measurable measurable_const
  have hA : MeasurableSet[mΩ] A := hB A hAB
  have hLower : 0 ≤ ∫ ω in A, Y ω ∂μ := by
    rw [sourceL2Projection_setIntegral_eq μ B hB X hX A hAB]
    exact setIntegral_nonneg_of_ae hPos
  have hUpper : (∫ ω in A, Y ω ∂μ) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem hA] with ω hω using hω
  have hZero : (∫ ω in A, Y ω ∂μ) = 0 := le_antisymm hUpper hLower
  let f : Ω → ℝ := A.indicator (fun ω => -Y ω)
  have hFInt : Integrable f μ := hInt.neg.indicator hA
  have hFNonneg (ω : Ω) : 0 ≤ f ω := by
    by_cases hω : ω ∈ A
    · simpa only [f, Set.indicator_of_mem hω] using neg_nonneg.mpr hω
    · simp [f, hω]
  have hFIntegral : (∫ ω, f ω ∂μ) = 0 := by
    rw [show f = A.indicator (fun ω => -Y ω) by rfl, integral_indicator hA,
      integral_neg, hZero, neg_zero]
  have hFZero : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hFNonneg hFInt).mp hFIntegral
  filter_upwards [hFZero] with ω hω
  by_cases h : 0 ≤ Y ω
  · exact h
  · have hωA : ω ∈ A := (lt_of_not_ge h).le
    have hEq : -Y ω = 0 := by simpa only [f, Set.indicator_of_mem hωA, Pi.zero_apply] using hω
    exact le_of_eq (neg_eq_zero.mp hEq).symm

/-- Linearity of the actual orthogonal projection passes to the chosen
representatives as AE subtraction, the identity used by source truncations. -/
theorem sourceL2Projection_sub_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X Z : Ω → ℝ) (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ) :
    sourceL2ConditionalProjection μ B hB (Z - X) (hZ.sub hX) =ᵐ[μ]
      sourceL2ConditionalProjection μ B hB Z hZ - sourceL2ConditionalProjection μ B hB X hX := by
  have hClass : (condExpL2 ℝ ℝ hB ((hZ.sub hX).toLp (Z - X)) : Lp ℝ 2 μ) =
      (condExpL2 ℝ ℝ hB (hZ.toLp Z) : Lp ℝ 2 μ) -
        (condExpL2 ℝ ℝ hB (hX.toLp X) : Lp ℝ 2 μ) := by
    rw [MemLp.toLp_sub, map_sub]
    rfl
  have hRawSub := Lp.coeFn_sub (condExpL2 ℝ ℝ hB (hZ.toLp Z) : Lp ℝ 2 μ)
    (condExpL2 ℝ ℝ hB (hX.toLp X) : Lp ℝ 2 μ)
  rw [← hClass] at hRawSub
  filter_upwards [hRawSub, sourceL2Projection_raw_ae_eq μ B hB (Z - X) (hZ.sub hX),
    sourceL2Projection_raw_ae_eq μ B hB Z hZ, sourceL2Projection_raw_ae_eq μ B hB X hX]
    with ω hsub hdiff hZω hXω
  simpa only [Pi.sub_apply, hdiff, hZω, hXω] using hsub

/-- Positivity and linearity give the source monotonicity of projections. -/
theorem sourceL2Projection_mono
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X Z : Ω → ℝ) (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ)
    (hOrder : X ≤ᵐ[μ] Z) :
    sourceL2ConditionalProjection μ B hB X hX ≤ᵐ[μ]
      sourceL2ConditionalProjection μ B hB Z hZ := by
  have hDiffPos : 0 ≤ᵐ[μ] (Z - X) := hOrder.mono fun ω h => sub_nonneg.mpr h
  filter_upwards [sourceL2Projection_nonneg μ B hB (Z - X) (hZ.sub hX) hDiffPos,
    sourceL2Projection_sub_ae μ B hB X Z hX hZ] with ω hpos hsub
  change 0 ≤ sourceL2ConditionalProjection μ B hB (Z - X) (hZ.sub hX) ω at hpos
  rw [hsub] at hpos
  exact sub_nonneg.mp hpos

/-- Mathlib's L² operator used above is definitionally the source
orthogonal projection onto the closed B-measurable L² subspace. -/
theorem sourceL2Projection_is_orthogonalProjection
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) :
    letI : MeasurableSpace Ω := mΩ
    letI : Fact (B ≤ mΩ) := ⟨hB⟩
    condExpL2 ℝ ℝ hB = (lpMeas ℝ ℝ B 2 μ).orthogonalProjectionOnto := by
  rfl

end ProSto.Conditioning
