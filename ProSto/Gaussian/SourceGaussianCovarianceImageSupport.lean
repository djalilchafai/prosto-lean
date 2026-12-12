import ProSto.Gaussian.GaussianSingularSupport
import ProSto.Gaussian.GaussianDensityInvertible
import ProSto.Gaussian.GvecSourceGaussianLimit
import Mathlib.MeasureTheory.Measure.Support

/-! French line 736. The topological support of a Gaussian observation is
the full affine image of its covariance, including for singular covariance. -/

open MeasureTheory ProbabilityTheory Set
open scoped MatrixOrder Topology

namespace ProSto.Gaussian

private theorem gaussian_affine_image_support {n : ℕ} (m : EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef) :
    (multivariateGaussian m K).support =
      {x | x - m ∈ LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) K).toLinearMap} := by
  let A := CFC.sqrt K
  let V := fun (M : Matrix (Fin n) (Fin n) ℝ) =>
    LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)
  have hAT : A.transpose = A := by simpa using hA.isHermitian.eq
  have hGram : K = A * A.transpose := by
    rw [hAT]
    exact (CFC.sqrt_mul_sqrt_self K hK.nonneg).symm
  have hV : V A = V K := by
    ext x
    exact (mem_euclidean_matrix_range_iff A x).trans
      ((gram_image_eq A K hA hGram) ▸ (mem_euclidean_matrix_range_iff K x).symm)
  let T := fun z => m + Matrix.toEuclideanCLM (𝕜 := ℝ) A z
  have hT : Continuous T := continuous_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous
  have hac : (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪ stdGaussian _ := by
    rw [standard_gaussian_euclidean_has_density]
    apply withDensity_absolutelyContinuous' (by fun_prop)
    exact Filter.Eventually.of_forall (fun z => by positivity)
  change ((stdGaussian _).map T).support = {x | x - m ∈ V K}
  rw [← hV]
  apply Set.Subset.antisymm
  · apply Measure.support_subset_of_isClosed ((V A).isClosed_of_finiteDimensional.preimage
      (continuous_id.sub continuous_const))
    apply (ae_map_iff hT.measurable.aemeasurable
      ((V A).isClosed_of_finiteDimensional.measurableSet.preimage
        (measurable_id.sub measurable_const))).mpr
    exact Filter.Eventually.of_forall (fun z => ⟨z, by simp [T]⟩)
  · rintro x ⟨z, hz⟩
    have hx : T z = x := by
      change Matrix.toEuclideanCLM (𝕜 := ℝ) A z = x - m at hz
      dsimp [T]; rw [hz]; abel
    apply (Measure.mem_support_iff_forall x).2
    intro U hU
    have hU' : T ⁻¹' U ∈ 𝓝 z := hT.continuousAt.preimage_mem_nhds (hx.symm ▸ hU)
    exact (hac.pos_mono (volume.measure_pos_of_mem_nhds hU')).trans_le
      (Measure.le_map_apply hT.measurable.aemeasurable U)

/-- Exact support for the actual mean and covariance of the observation. -/
theorem source_gaussian_covariance_image_support {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (X : Ω → EuclideanSpace ℝ (Fin n))
    (hm : Measurable X) (hg : HasGaussianLaw X P) :
    (P.map X).support = {x | x - (∫ ω, X ω ∂P) ∈
      LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) (sourceGvecCov P X)).toLinearMap} := by
  obtain ⟨hparam, hlaw⟩ := gvec_gaussian_actual_law X hm hg
  rw [hlaw]
  exact gaussian_affine_image_support _ _ hparam.1

end ProSto.Gaussian
