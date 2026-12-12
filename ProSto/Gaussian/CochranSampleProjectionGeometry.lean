import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The sample-mean and residual projection formulas

Source: `ch-gaussiennes.tex:344–358`. In `ℝⁿ`, the projection onto the
constant-vector line is the empirical mean times `1ₙ`; projection onto its
orthogonal complement is the centered residual vector. The line has dimension
one and its orthogonal complement dimension `n-1`.
-/

open scoped BigOperators

namespace ProSto.Gaussian

noncomputable def cochranOnesVector (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin n, EuclideanSpace.single i (1 : ℝ)

@[simp]
theorem cochranOnesVector_apply {n : ℕ} (i : Fin n) :
    cochranOnesVector n i = 1 := by
  simp [cochranOnesVector]

noncomputable def cochranEmpiricalMean (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i, x i) / n

noncomputable def cochranMeanSubspace (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  ℝ ∙ cochranOnesVector n

/-- The empirical mean of a constant vector is that constant. -/
theorem cochranEmpiricalMean_smul_ones {n : ℕ} (hn : 0 < n) (m : ℝ) :
    cochranEmpiricalMean n (m • cochranOnesVector n) = m := by
  simp [cochranEmpiricalMean, cochranOnesVector_apply, Finset.sum_const,
    nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- Translation by a constant vector shifts the empirical mean by that
constant. -/
theorem cochranEmpiricalMean_sub_smul_ones {n : ℕ} (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) (m : ℝ) :
    cochranEmpiricalMean n (x - m • cochranOnesVector n) =
      cochranEmpiricalMean n x - m := by
  simp [cochranEmpiricalMean, cochranOnesVector_apply, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- The projection onto `ℝ 1ₙ` is exactly empirical averaging. -/
theorem cochran_meanSubspace_starProjection_eq_empiricalMean
    {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    (cochranMeanSubspace n).starProjection x =
      cochranEmpiricalMean n x • cochranOnesVector n := by
  let u := cochranOnesVector n
  let c := cochranEmpiricalMean n x
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [cochranMeanSubspace, Submodule.mem_span_singleton]
    exact ⟨c, rfl⟩
  · intro w hw
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_singleton.mp hw)
    have hsum : inner ℝ (x - c • u) u = 0 := by
      rw [inner_sub_left, inner_smul_left]
      have hx : inner ℝ x u = ∑ i, x i := by
        simp [u, cochranOnesVector, PiLp.inner_apply]
      have hu : inner ℝ u u = n := by
        rw [PiLp.inner_apply]
        simp [u, cochranOnesVector]
      rw [hx, hu]
      simp [c, cochranEmpiricalMean]
      field_simp [Nat.cast_ne_zero.mpr hn.ne']
      ring
    rw [inner_smul_right, hsum]
    simp

/-- Orthogonal projection onto the centered-residual subspace is the
complement of the mean projection, hence `x - mₙ(x)1ₙ`. -/
theorem cochran_residualSubspace_starProjection_eq_centered
    {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    ((cochranMeanSubspace n)ᗮ).starProjection x =
      x - cochranEmpiricalMean n x • cochranOnesVector n := by
  rw [Submodule.starProjection_orthogonal]
  change x - (cochranMeanSubspace n).starProjection x = _
  rw [cochran_meanSubspace_starProjection_eq_empiricalMean hn x]

/-- The empirical-mean subspace has dimension one. -/
theorem cochran_meanSubspace_finrank {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (cochranMeanSubspace n) = 1 := by
  apply finrank_span_singleton
  intro h
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x ⟨0, hn⟩) h
  have hcoord' : (cochranOnesVector n) ⟨0, hn⟩ = 1 := by
    simp [cochranOnesVector]
  rw [hcoord'] at hcoord
  norm_num at hcoord

/-- The residual subspace has dimension `n-1`, the chi-square degree of
freedom in the sample-variance corollary. -/
theorem cochran_residualSubspace_finrank {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ ((cochranMeanSubspace n)ᗮ) = n - 1 := by
  have hdim := Submodule.finrank_add_finrank_orthogonal (cochranMeanSubspace n)
  have hone : Module.finrank ℝ (cochranMeanSubspace n) = 1 :=
    cochran_meanSubspace_finrank hn
  have hamb : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  omega

end ProSto.Gaussian
