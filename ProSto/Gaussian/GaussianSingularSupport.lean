import ProSto.Gaussian.GaudensAssembly
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The singular branch of `gaudens`, ch-gaussiennes.tex:223–249.
The canonical Gaussian measure is carried by the actual affine covariance
image, a Lebesgue null set when the covariance is singular. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder

namespace ProSto.Gaussian

/-- Range membership in Euclidean coordinates agrees with matrix column space. -/
theorem mem_euclidean_matrix_range_iff {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) K).toLinearMap ↔
      x.ofLp ∈ LinearMap.range (Matrix.toLin' K) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.ofLp, rfl⟩
  · rintro ⟨y, hy⟩
    refine ⟨WithLp.toLp 2 y, ?_⟩
    apply (WithLp.toLp_injective 2).eq_iff.mp
    simpa using congrArg (WithLp.toLp 2) hy

/-- A singular covariance has a proper image also in Euclidean coordinates. -/
theorem euclidean_matrix_range_ne_top {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : ¬ IsUnit K) :
    LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) K).toLinearMap ≠ ⊤ := by
  intro htop
  apply hK
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro y
  have hy : WithLp.toLp 2 y ∈ LinearMap.range
      (Matrix.toEuclideanCLM (𝕜 := ℝ) K).toLinearMap := by rw [htop]; trivial
  exact (mem_euclidean_matrix_range_iff K _).mp hy

/-- The full singular-support/no-density conclusion for the canonical law.
The assertion uses `μ ≪ volume` for existence of a Lebesgue density. -/
theorem multivariateGaussian_singular_support
    {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef) (hSing : ¬ IsUnit K) :
    let V := LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) K).toLinearMap
    let S := {x : EuclideanSpace ℝ (Fin n) | x - m ∈ V}
    V ≠ ⊤ ∧ MeasurableSet S ∧ volume S = 0 ∧
      multivariateGaussian m K S = 1 ∧ ¬ multivariateGaussian m K ≪ volume := by
  classical
  let A := CFC.sqrt K
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
  have hAT : A.transpose = A := by simpa using hA.isHermitian.eq
  have hGram : K = A * A.transpose := by
    rw [hAT]
    exact (CFC.sqrt_mul_sqrt_self K hK.nonneg).symm
  let V := LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) K).toLinearMap
  let S := {x : EuclideanSpace ℝ (Fin n) | x - m ∈ V}
  have hV : V ≠ ⊤ := euclidean_matrix_range_ne_top K hSing
  have hS : MeasurableSet S :=
    V.isClosed_of_finiteDimensional.measurableSet.preimage (by fun_prop)
  have hzero : volume S = 0 := by
    change volume ((fun x : EuclideanSpace ℝ (Fin n) => x + (-m)) ⁻¹' (V : Set _)) = 0
    rw [measure_preimage_add_right]
    exact Measure.addHaar_submodule volume V hV
  have hpoint (z : EuclideanSpace ℝ (Fin n)) :
      m + Matrix.toEuclideanCLM (𝕜 := ℝ) A z ∈ S := by
    change m + Matrix.toEuclideanCLM (𝕜 := ℝ) A z - m ∈ V
    rw [add_sub_cancel_left]
    apply (mem_euclidean_matrix_range_iff K _).mpr
    rw [← gram_image_eq A K hA hGram]
    exact ⟨z.ofLp, rfl⟩
  have hone : multivariateGaussian m K S = 1 := by
    rw [multivariateGaussian, Measure.map_apply (by fun_prop) hS]
    have hp : (fun z => m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt K) z) ⁻¹' S =
        Set.univ := Set.eq_univ_of_forall hpoint
    rw [hp, measure_univ]
  refine ⟨hV, hS, hzero, hone, ?_⟩
  intro hac
  have hz := hac hzero
  rw [hone] at hz
  exact one_ne_zero hz

end ProSto.Gaussian
