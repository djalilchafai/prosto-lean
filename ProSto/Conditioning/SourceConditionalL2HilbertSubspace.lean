import ProSto.Conditioning.SourceL2ConditionalProjection
import Mathlib.Analysis.InnerProductSpace.Dual

/-! The Hilbert-space subspace and orthogonal-characterization clauses in
`ch-conditionnement.tex:claim-297-69`. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- The subspace of B-measurable L² classes is complete, hence closed in the
ambient L² Hilbert space. -/
theorem sourceL2_measurableSubspace_complete
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (B : MeasurableSpace Ω) (hB : B ≤ mΩ) :
    letI : MeasurableSpace Ω := mΩ
    letI : Fact (B ≤ mΩ) := ⟨hB⟩
    CompleteSpace (lpMeas ℝ ℝ B 2 μ) := by
  letI : MeasurableSpace Ω := mΩ
  letI : Fact (B ≤ mΩ) := ⟨hB⟩
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  infer_instance

/-- As a subspace of the original L² space, the B-measurable classes form a
closed subset. -/
theorem sourceL2_measurableSubspace_closed
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (B : MeasurableSpace Ω) (hB : B ≤ mΩ) :
    letI : MeasurableSpace Ω := mΩ
    letI : Fact (B ≤ mΩ) := ⟨hB⟩
    IsClosed (lpMeas ℝ ℝ B 2 μ : Set (Lp ℝ 2 μ)) := by
  letI : MeasurableSpace Ω := mΩ
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact isClosed_aestronglyMeasurable hB

/-- The source projection is the unique element of the measurable L²
subspace whose inner products against that subspace agree with those of X. -/
theorem sourceL2_projection_inner_characterization
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → ℝ) (hX : MemLp X 2 μ) :
    letI : MeasurableSpace Ω := mΩ
    letI : Fact (B ≤ mΩ) := ⟨hB⟩
    ∃! y : lpMeas ℝ ℝ B 2 μ,
      ∀ z : lpMeas ℝ ℝ B 2 μ,
        inner ℝ (y : Lp ℝ 2 μ) (z : Lp ℝ 2 μ) =
          inner ℝ (hX.toLp X : Lp ℝ 2 μ) (z : Lp ℝ 2 μ) := by
  letI : MeasurableSpace Ω := mΩ
  letI : Fact (B ≤ mΩ) := ⟨hB⟩
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let K := lpMeas ℝ ℝ B 2 μ
  let x : Lp ℝ 2 μ := hX.toLp X
  refine ⟨K.orthogonalProjectionOnto x, ?_, ?_⟩
  · intro z
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
      z x
  · intro y hy
    apply Subtype.ext
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := K)
      (u := x) (v := y)
    · exact y.property
    · intro z hz
      have h := hy ⟨z, hz⟩
      have h' : inner ℝ (y : Lp ℝ 2 μ) z = inner ℝ x z := by simpa using h
      calc
        inner ℝ (x - (y : Lp ℝ 2 μ)) z =
          inner ℝ x z - inner ℝ (y : Lp ℝ 2 μ) z := by
          rw [inner_sub_left]
        _ = 0 := by rw [h']; ring

/-- Fréchet–Riesz represents the bounded functional `z ↦ ⟪X,z⟫` on the
measurable L² subspace. -/
theorem sourceL2_frechetRiesz_surjective
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (B : MeasurableSpace Ω) (hB : B ≤ mΩ) :
    letI : MeasurableSpace Ω := mΩ
    letI : Fact (B ≤ mΩ) := ⟨hB⟩
    Function.Surjective (InnerProductSpace.toDualMap ℝ (lpMeas ℝ ℝ B 2 μ)) := by
  letI : MeasurableSpace Ω := mΩ
  letI : Fact (B ≤ mΩ) := ⟨hB⟩
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let K := lpMeas ℝ ℝ B 2 μ
  exact (InnerProductSpace.toDual ℝ K).surjective

end ProSto.Conditioning
