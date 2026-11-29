import ProSto.Conditioning.SourceConditionalL2HilbertSubspace

/-! Least-squares characterization of the L² conditional expectation from
`ch-conditionnement.tex:claim-311-73`. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace ProSto.Conditioning

/-- Squared error as an expectation on equivalence classes in L². -/
noncomputable def sourceL2SquaredLoss
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x y : Lp ℝ 2 μ) : ℝ :=
  ∫ ω, ((x - y : Lp ℝ 2 μ) ω) ^ 2 ∂μ

/-- The integral of the square of an L² difference is the squared Hilbert
norm of its class. -/
theorem sourceL2_integral_sq_eq_norm_sq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x y : Lp ℝ 2 μ) :
    (∫ ω, ((x - y : Lp ℝ 2 μ) ω) ^ 2 ∂μ) = ‖x - y‖ ^ 2 := by
  calc
    (∫ ω, ((x - y : Lp ℝ 2 μ) ω) ^ 2 ∂μ) =
        ∫ ω, inner ℝ ((x - y : Lp ℝ 2 μ) ω) ((x - y : Lp ℝ 2 μ) ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      simp [pow_two]
    _ = inner ℝ (x - y) (x - y) := (L2.inner_def (x - y) (x - y)).symm
    _ = ‖x - y‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- Orthogonal projection onto the B-measurable L² subspace minimizes the
squared L² loss against every B-measurable class. -/
theorem sourceL2_condExpL2_least_squares
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (x : Lp ℝ 2 μ) :
    letI : MeasurableSpace Ω := mΩ
    letI : Fact (B ≤ mΩ) := ⟨hB⟩
    ∀ y : lpMeas ℝ ℝ B 2 μ,
      ‖x - (condExpL2 ℝ ℝ hB x : Lp ℝ 2 μ)‖ ^ 2 ≤ ‖x - (y : Lp ℝ 2 μ)‖ ^ 2 := by
  letI : MeasurableSpace Ω := mΩ
  letI : Fact (B ≤ mΩ) := ⟨hB⟩
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let K := lpMeas ℝ ℝ B 2 μ
  have hmin := K.starProjection_minimal x
  have hle (y : K) : ‖x - K.starProjection x‖ ≤ ‖x - (y : Lp ℝ 2 μ)‖ := by
    rw [hmin]
    exact ciInf_le (by
      refine ⟨0, ?_⟩
      rintro z ⟨w, rfl⟩
      exact norm_nonneg _) y
  intro y
  have hprojection : (condExpL2 ℝ ℝ hB x : Lp ℝ 2 μ) = K.starProjection x := by
    rfl
  rw [hprojection]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hle y)

/-- The conditional-expectation projection is the unique minimizer of the
source mean-square error over the B-measurable L² classes. -/
theorem sourceL2_condExpL2_unique_least_squares
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (x : Lp ℝ 2 μ) :
    letI : MeasurableSpace Ω := mΩ
    letI : Fact (B ≤ mΩ) := ⟨hB⟩
    ∃! y : lpMeas ℝ ℝ B 2 μ,
      ∀ z : lpMeas ℝ ℝ B 2 μ,
        sourceL2SquaredLoss μ x (y : Lp ℝ 2 μ) ≤
          sourceL2SquaredLoss μ x (z : Lp ℝ 2 μ) := by
  letI : MeasurableSpace Ω := mΩ
  letI : Fact (B ≤ mΩ) := ⟨hB⟩
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let K := lpMeas ℝ ℝ B 2 μ
  let p : K := condExpL2 ℝ ℝ hB x
  have hpProjection : (p : Lp ℝ 2 μ) = K.starProjection x := rfl
  have hpNorm : ‖x - (p : Lp ℝ 2 μ)‖ = ⨅ z : K, ‖x - (z : Lp ℝ 2 μ)‖ := by
    rw [hpProjection]
    exact K.starProjection_minimal x
  have hLossNorm (y : K) : sourceL2SquaredLoss μ x (y : Lp ℝ 2 μ) =
      ‖x - (y : Lp ℝ 2 μ)‖ ^ 2 := by
    simpa [sourceL2SquaredLoss, Lp.coeFn_sub] using
      sourceL2_integral_sq_eq_norm_sq μ x (y : Lp ℝ 2 μ)
  have hpMin : ∀ z : K,
      sourceL2SquaredLoss μ x (p : Lp ℝ 2 μ) ≤
        sourceL2SquaredLoss μ x (z : Lp ℝ 2 μ) := by
    intro z
    rw [hLossNorm, hLossNorm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (by
      rw [hpNorm]
      exact ciInf_le (⟨0, by rintro w ⟨v, rfl⟩; exact norm_nonneg _⟩) z)
  refine ⟨p, hpMin, ?_⟩
  intro y hy
  have hLossEq : sourceL2SquaredLoss μ x (y : Lp ℝ 2 μ) =
      sourceL2SquaredLoss μ x (p : Lp ℝ 2 μ) := le_antisymm (hy p) (hpMin y)
  have hNormEq : ‖x - (y : Lp ℝ 2 μ)‖ = ‖x - (p : Lp ℝ 2 μ)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← hLossNorm y, ← hLossNorm p, hLossEq]
  have hyNormMin : ‖x - (y : Lp ℝ 2 μ)‖ = ⨅ z : K, ‖x - (z : Lp ℝ 2 μ)‖ :=
    hNormEq.trans hpNorm
  have hyOrthogonal := (K.norm_eq_iInf_iff_inner_eq_zero y.property).mp hyNormMin
  apply Subtype.ext
  calc
    (y : Lp ℝ 2 μ) = K.starProjection x :=
      (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (K := K) (u := x) (v := (y : Lp ℝ 2 μ)) y.property hyOrthogonal).symm
    _ = (p : Lp ℝ 2 μ) := hpProjection.symm

end ProSto.Conditioning
