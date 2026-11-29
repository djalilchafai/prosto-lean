import ProSto.Gaussian.GaussianCovarianceMatrixConstruction

/-! Source occurrence `ch-gaussiennes.tex:claim-32-199`, lines 32–41.
This gives the general finite-second-moment coordinate formula for the
covariance matrix, without assuming the law is Gaussian. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory

namespace ProSto.Gaussian

/-- The vector mean of the identity random vector under a probability law. -/
noncomputable def sourceVectorMean
    {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Measure (EuclideanSpace ℝ n)) : EuclideanSpace ℝ n :=
  ∫ x, x ∂μ

/-- The raw coordinate second-moment matrix. -/
noncomputable def sourceVectorRawSecondMomentMatrix
    {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Measure (EuclideanSpace ℝ n)) : Matrix n n ℝ :=
  fun i j => ∫ x, x i * x j ∂μ

/-- The mean outer-product matrix `m mᵀ`. -/
noncomputable def sourceVectorMeanOuterMatrix
    {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Measure (EuclideanSpace ℝ n)) : Matrix n n ℝ :=
  fun i j => sourceVectorMean μ i * sourceVectorMean μ j

/-- The matrix expectation of the centered outer product
`(X - m)(X - m)ᵀ`, written entrywise. -/
noncomputable def sourceVectorCenteredSecondMomentMatrix
    {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Measure (EuclideanSpace ℝ n)) : Matrix n n ℝ :=
  fun i j => ∫ x,
    (x i - sourceVectorMean μ i) * (x j - sourceVectorMean μ j) ∂μ

/-- For any square-integrable finite-dimensional law, the entry of the
covariance matrix built from `covarianceBilin` is the usual covariance of the
two coordinate projections. -/
theorem source_vector_covarianceMatrix_entry_of_memLp
    {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Measure (EuclideanSpace ℝ n)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun x : EuclideanSpace ℝ n => x) 2 μ) (i j : n) :
    gaussianCovarianceMatrix μ i j =
      covariance (fun x : EuclideanSpace ℝ n => x i)
        (fun x : EuclideanSpace ℝ n => x j) μ := by
  rw [gaussianCovarianceMatrix, LinearMap.toMatrix₂_apply]
  change covarianceBilin μ (EuclideanSpace.basisFun n ℝ i)
      (EuclideanSpace.basisFun n ℝ j) = _
  rw [covarianceBilin_apply_eq_cov hX]
  congr 1 <;> funext x <;> simp [PiLp.inner_apply]

/-- The same covariance-matrix entry is the joint second moment minus the
product of the coordinate means, matching the source's formula
`E[XXᵀ] - mmᵀ`. -/
theorem source_vector_covarianceMatrix_entry_eq_secondMoment_sub_meanProduct
    {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Measure (EuclideanSpace ℝ n)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun x : EuclideanSpace ℝ n => x) 2 μ) (i j : n) :
    gaussianCovarianceMatrix μ i j =
      μ[fun x : EuclideanSpace ℝ n => x i * x j] -
        μ[fun x => x i] * μ[fun x => x j] := by
  let Li : EuclideanSpace ℝ n →L[ℝ] ℝ := EuclideanSpace.proj i
  let Lj : EuclideanSpace ℝ n →L[ℝ] ℝ := EuclideanSpace.proj j
  rw [source_vector_covarianceMatrix_entry_of_memLp μ hX i j,
    covariance_eq_sub]
  · rfl
  · exact hX.continuousLinearMap_comp Li
  · exact hX.continuousLinearMap_comp Lj

/-- A square-integrable random vector has the coordinatewise mean obtained by
integrating the vector itself. -/
theorem source_vector_mean_coordinate
    {Ω : Type*} [MeasurableSpace Ω]
    {n : Type*} [Fintype n] [DecidableEq n]
    (P : Measure Ω) [IsFiniteMeasure P]
    (X : Ω → EuclideanSpace ℝ n) (hX : Integrable X P) (i : n) :
    (∫ ω, X ω ∂P) i = ∫ ω, X ω i ∂P := by
  let L : EuclideanSpace ℝ n →L[ℝ] ℝ := EuclideanSpace.proj i
  simpa [L] using (L.integral_comp_comm hX).symm

/-- Matrix-level centered-moment identity from the source, for every
finite-second-moment vector law. -/
theorem source_vector_covarianceMatrix_eq_centeredSecondMomentMatrix
    {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Measure (EuclideanSpace ℝ n)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun x : EuclideanSpace ℝ n => x) 2 μ) :
    gaussianCovarianceMatrix μ = sourceVectorCenteredSecondMomentMatrix μ := by
  ext i j
  rw [source_vector_covarianceMatrix_entry_of_memLp μ hX i j]
  rw [sourceVectorCenteredSecondMomentMatrix]
  rw [covariance]
  have hmeanI : μ[fun x : EuclideanSpace ℝ n => x i] = sourceVectorMean μ i := by
    change (∫ x, x i ∂μ) = _
    rw [← source_vector_mean_coordinate μ (fun x : EuclideanSpace ℝ n => x)
      (hX.integrable (by norm_num)) i]
    rfl
  have hmeanJ : μ[fun x : EuclideanSpace ℝ n => x j] = sourceVectorMean μ j := by
    change (∫ x, x j ∂μ) = _
    rw [← source_vector_mean_coordinate μ (fun x : EuclideanSpace ℝ n => x)
      (hX.integrable (by norm_num)) j]
    rfl
  rw [hmeanI, hmeanJ]

/-- Matrix-level raw-moment identity `Cov(X)=E[XXᵀ]-mmᵀ` from the source. -/
theorem source_vector_covarianceMatrix_eq_rawSecondMoment_sub_meanOuter
    {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Measure (EuclideanSpace ℝ n)) [IsProbabilityMeasure μ]
    (hX : MemLp (fun x : EuclideanSpace ℝ n => x) 2 μ) :
    gaussianCovarianceMatrix μ =
      sourceVectorRawSecondMomentMatrix μ - sourceVectorMeanOuterMatrix μ := by
  ext i j
  rw [source_vector_covarianceMatrix_entry_eq_secondMoment_sub_meanProduct μ hX i j]
  have hmeanI : sourceVectorMean μ i = μ[fun x : EuclideanSpace ℝ n => x i] := by
    change (∫ x, x ∂μ) i = _
    rw [source_vector_mean_coordinate μ (fun x : EuclideanSpace ℝ n => x)
      (hX.integrable (by norm_num)) i]
  have hmeanJ : sourceVectorMean μ j = μ[fun x : EuclideanSpace ℝ n => x j] := by
    change (∫ x, x ∂μ) j = _
    rw [source_vector_mean_coordinate μ (fun x : EuclideanSpace ℝ n => x)
      (hX.integrable (by norm_num)) j]
  change (∫ x, x i * x j ∂μ) - (∫ x, x i ∂μ) * (∫ x, x j ∂μ) =
    (sourceVectorRawSecondMomentMatrix μ) i j -
      (sourceVectorMeanOuterMatrix μ) i j
  rw [sourceVectorRawSecondMomentMatrix, sourceVectorMeanOuterMatrix,
    hmeanI.symm, hmeanJ.symm]

/-- The finite-dimensional identity map is square-integrable whenever each
coordinate is square-integrable, matching the componentwise hypothesis in
the source. -/
theorem source_vector_memLp_two_of_coordinate_memLp
    {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Measure (EuclideanSpace ℝ n))
    (hcoord : ∀ i, MemLp (fun x : EuclideanSpace ℝ n => x i) 2 μ) :
    MemLp (fun x : EuclideanSpace ℝ n => x) 2 μ := by
  exact MemLp.of_eval_piLp hcoord

/-- Source-facing covariance package under the source's componentwise
square-integrability assumption. It states both displayed matrix expectation
identities explicitly. -/
theorem source_vector_covariance_moment_identities
    {n : Type*} [Fintype n] [DecidableEq n]
    (μ : Measure (EuclideanSpace ℝ n)) [IsProbabilityMeasure μ]
    (hcoord : ∀ i, MemLp (fun x : EuclideanSpace ℝ n => x i) 2 μ) :
    gaussianCovarianceMatrix μ = sourceVectorCenteredSecondMomentMatrix μ ∧
      gaussianCovarianceMatrix μ =
        sourceVectorRawSecondMomentMatrix μ - sourceVectorMeanOuterMatrix μ := by
  have hX := source_vector_memLp_two_of_coordinate_memLp μ hcoord
  exact ⟨source_vector_covarianceMatrix_eq_centeredSecondMomentMatrix μ hX,
    source_vector_covarianceMatrix_eq_rawSecondMoment_sub_meanOuter μ hX⟩

end ProSto.Gaussian
