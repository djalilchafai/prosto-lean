import ProSto.Gaussian.SourceSingularGaussianConditionalLaw
import ProSto.Gaussian.SourceVectorCovarianceMatrixMoments
import ProSto.Gaussian.VgcovSourceIndependence

/-! French lines 766–775. The centered vector residual is independent of X.
Its raw second-moment expansion gives the Schur conditional covariance. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory InnerProductSpace

namespace ProSto.Gaussian

private theorem pseudoinverse_of_invertible_covariance {p : ℕ} (K : Matrix (Fin p) (Fin p) ℝ)
    (hs : K.IsHermitian) (h : IsUnit K.det) : covariancePseudoinverse K = K⁻¹ := by
  have he := (covariancePseudoinverse_properties K hs).2.2.1
  have he' := congrArg (fun A => K⁻¹ * A * K⁻¹) he
  simpa only [← mul_assoc, Matrix.nonsing_inv_mul K h, one_mul,
    mul_assoc (covariancePseudoinverse K) K, Matrix.mul_nonsing_inv K h, mul_one] using he'

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (hmX : Measurable X) (hmY : Measurable Y) (hg : HasGaussianLaw (fun ω => (X ω,Y ω)) P)
    (hmx : (∫ ω, X ω ∂P) = 0) (hmy : (∫ ω, Y ω ∂P) = 0)
    (hinv : IsUnit (sourceGaussianCovarianceBlock P X X).det)

include hmX hmY hg hmx hmy hinv

/-- The original regression residual agrees with the coordinatewise definition
using actual conditional expectations, is centered Gaussian and is independent
of the whole predictor; every pair of its and the predictor's coordinates is
orthogonal in the original real L² space. -/
theorem source_centered_regression_residual_independence :
    let K := sourceGaussianCovarianceBlock P X X
    let C := sourceGaussianCovarianceBlock P X Y
    let S := sourceGaussianCovarianceBlock P Y Y - C.transpose * K⁻¹ * C
    let R := fun ω => Y ω - regressionCoefficient C K⁻¹ (X ω)
    (∀ j, (fun ω => R ω j) =ᵐ[P] fun ω =>
      Y ω j - P[fun z => Y z j | MeasurableSpace.comap X inferInstance] ω) ∧
      HasLaw R (multivariateGaussian 0 S) P ∧ (∫ ω, R ω ∂P) = 0 ∧
      (∀ j i, (∫ ω, R ω j * X ω i ∂P) = 0) ∧
      sourceGaussianCovarianceBlock P R R = S ∧ IndepFun R X P := by
  let K := sourceGaussianCovarianceBlock P X X
  let C := sourceGaussianCovarianceBlock P X Y
  let S := sourceGaussianCovarianceBlock P Y Y - C.transpose * K⁻¹ * C
  let R := fun ω => Y ω - regressionCoefficient C K⁻¹ (X ω)
  have hs : K.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext i j; exact covariance_comm _ _
  have hG := pseudoinverse_of_invertible_covariance K hs hinv
  obtain ⟨_,hR,hRR,hRX,hi⟩ := source_singular_gaussian_regression_residual P X Y hmX hmY hg
  simp only [hmx,hmy,sub_zero,show covariancePseudoinverse (sourceGaussianCovarianceBlock P X X) =
    (sourceGaussianCovarianceBlock P X X)⁻¹ from hG] at hR hRR hRX hi
  have hmean : (∫ ω, R ω ∂P) = 0 := hR.integral_eq.trans integral_id_multivariateGaussian
  have hce := (source_singular_gaussian_conditional_law P X Y hmX hmY hg).2.2.1
  simp only [hmx,hmy,sub_zero,zero_add,show covariancePseudoinverse (sourceGaussianCovarianceBlock P X X) =
    (sourceGaussianCovarianceBlock P X X)⁻¹ from hG] at hce
  refine ⟨?_, hR,hmean,?_,hRR,hi⟩
  · intro j
    let π := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ)
    filter_upwards [hce, π.comp_condExp_comm (m := MeasurableSpace.comap X inferInstance)
      hg.snd.integrable] with ω hc he
    change (Y ω j) - π (regressionCoefficient C K⁻¹ (X ω)) = Y ω j - P[π ∘ Y | MeasurableSpace.comap X inferInstance] ω
    exact congrArg (Y ω j - ·) ((congrArg π hc.symm).trans he)
  · intro j i
    have hcov : covariance (fun ω => R ω j) (fun ω => X ω i) P = 0 :=
      congrFun (congrFun hRX j) i
    have hr : MemLp (fun ω => R ω j) 2 P := hR.hasGaussianLaw.memLp_two.continuousLinearMap_comp
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ)
    have hx : MemLp (fun ω => X ω i) 2 P := hg.fst.memLp_two.continuousLinearMap_comp
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ)
    rw [covariance_eq_sub hr hx, ← source_vector_mean_coordinate P R hR.hasGaussianLaw.integrable j,
      hmean] at hcov
    simpa only [PiLp.zero_apply,zero_mul,sub_zero,Pi.mul_apply] using hcov

omit hmX hmY hg hmx hmy hinv

/-- Expectation of a finite random matrix, entry by entry. -/
noncomputable def regressionMatrixMean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m n : ℕ} (f : Ω → Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => ∫ ω, f ω i j ∂P

private theorem matrixMean_mul_left {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m n l : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) (f : Ω → Matrix (Fin m) (Fin n) ℝ)
    (hf : ∀ i j, Integrable (fun ω => f ω i j) P) :
    regressionMatrixMean P (fun ω => A * f ω) = A * regressionMatrixMean P f := by
  ext i j
  simp only [regressionMatrixMean,Matrix.mul_apply]
  rw [integral_finsetSum _ (fun k _ => (hf k j).const_mul _)]
  simp only [integral_const_mul]

private theorem matrixMean_mul_right {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m n l : ℕ} (f : Ω → Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin n) (Fin l) ℝ)
    (hf : ∀ i j, Integrable (fun ω => f ω i j) P) :
    regressionMatrixMean P (fun ω => f ω * A) = regressionMatrixMean P f * A := by
  ext i j
  simp only [regressionMatrixMean,Matrix.mul_apply]
  rw [integral_finsetSum _ (fun k _ => (hf i k).mul_const _)]
  simp only [integral_mul_const]

private theorem centered_outer_mean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m n : ℕ} (U : Ω → EuclideanSpace ℝ (Fin m))
    (V : Ω → EuclideanSpace ℝ (Fin n)) (hu : MemLp U 2 P) (hv : MemLp V 2 P)
    (h0 : (∫ ω, U ω ∂P) = 0) :
    regressionMatrixMean P (fun ω => vecMulVec (U ω).ofLp (V ω).ofLp) =
      sourceGaussianCovarianceBlock P U V := by
  ext i j
  have hUi : MemLp (fun ω => U ω i) 2 P := hu.continuousLinearMap_comp
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
  have hVj : MemLp (fun ω => V ω j) 2 P := hv.continuousLinearMap_comp
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  change (∫ ω, U ω i * V ω j ∂P) = covariance _ _ P
  rw [covariance_eq_sub hUi hVj, ← source_vector_mean_coordinate P U (hu.integrable (by norm_num)) i, h0]
  simp only [PiLp.zero_apply,zero_mul,sub_zero,Pi.mul_apply]

private theorem integrable_outer_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {U : Ω → EuclideanSpace ℝ (Fin m)} {V : Ω → EuclideanSpace ℝ (Fin n)}
    (hu : MemLp U 2 P) (hv : MemLp V 2 P) (i : Fin m) (j : Fin n) :
    Integrable (fun ω => vecMulVec (U ω).ofLp (V ω).ofLp i j) P :=
  (hu.continuousLinearMap_comp (EuclideanSpace.proj i :
    EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)).integrable_mul
    (hv.continuousLinearMap_comp (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))

include hmX hmY hg hmx hmy hinv

/-- Centered raw second moments, the four-term expansion under expectation,
its Schur reduction and the actual conditional distribution. Matrix expectations
are expressed entrywise over the original sample space. -/
theorem source_centered_regression_residual_expansion :
    let K := sourceGaussianCovarianceBlock P X X
    let C := sourceGaussianCovarianceBlock P X Y
    let L := sourceGaussianCovarianceBlock P Y Y
    let B := C.transpose * K⁻¹
    let D := B * C
    let S := L-D
    let R := fun ω => Y ω - regressionCoefficient C K⁻¹ (X ω)
    let expanded := fun ω => vecMulVec (Y ω).ofLp (Y ω).ofLp +
      B * vecMulVec (X ω).ofLp (X ω).ofLp * B.transpose -
      vecMulVec (Y ω).ofLp (X ω).ofLp * B.transpose -
      B * vecMulVec (X ω).ofLp (Y ω).ofLp
    (∀ ω, vecMulVec (R ω).ofLp (R ω).ofLp = expanded ω) ∧
      (fun i j => ∫ ω, R ω i * R ω j ∂P) = (fun i j => ∫ ω, expanded ω i j ∂P) ∧
      regressionMatrixMean P (fun ω => vecMulVec (Y ω).ofLp (Y ω).ofLp) = L ∧
      regressionMatrixMean P (fun ω => B * vecMulVec (X ω).ofLp (X ω).ofLp * B.transpose) = D ∧
      regressionMatrixMean P (fun ω => vecMulVec (Y ω).ofLp (X ω).ofLp * B.transpose) = D ∧
      regressionMatrixMean P (fun ω => B * vecMulVec (X ω).ofLp (Y ω).ofLp) = D ∧
      (fun i j => ∫ ω, expanded ω i j ∂P) = L+D-D-D ∧
      L+D-D-D = S ∧ sourceGaussianCovarianceBlock P R R = S ∧
      ∀ᵐ x ∂P.map X, condDistrib Y X P x = multivariateGaussian (regressionCoefficient C K⁻¹ x) S := by
  let K := sourceGaussianCovarianceBlock P X X
  let C := sourceGaussianCovarianceBlock P X Y
  let L := sourceGaussianCovarianceBlock P Y Y
  let B := C.transpose * K⁻¹
  let D := B * C
  let S := L-D
  let R := fun ω => Y ω - regressionCoefficient C K⁻¹ (X ω)
  let expanded := fun ω => vecMulVec (Y ω).ofLp (Y ω).ofLp +
      B * vecMulVec (X ω).ofLp (X ω).ofLp * B.transpose -
      vecMulVec (Y ω).ofLp (X ω).ofLp * B.transpose -
      B * vecMulVec (X ω).ofLp (Y ω).ofLp
  have hex (ω) : vecMulVec (R ω).ofLp (R ω).ofLp = expanded ω := by
    dsimp only [expanded,R,regressionCoefficient,matrixEuclideanMap_apply_ofLp]
    simp only [mul_vecMulVec,vecMulVec_mul,vecMul_transpose]
    ext i j
    change ((Y ω i - (B.mulVec (X ω).ofLp) i) * (Y ω j - (B.mulVec (X ω).ofLp) j)) = _
    simp only [Matrix.add_apply,Matrix.sub_apply,vecMulVec_apply]
    ring
  have hi : (fun i j => ∫ ω, R ω i * R ω j ∂P) = (fun i j => ∫ ω, expanded ω i j ∂P) := by
    funext i j
    exact integral_congr_ae (ae_of_all _ fun ω => congrFun (congrFun (hex ω) i) j)
  obtain ⟨_,hR,hmean,_,hRR,_⟩ := source_centered_regression_residual_independence P X Y hmX hmY hg hmx hmy hinv
  have raw : (fun i j => ∫ ω, R ω i * R ω j ∂P) = sourceGaussianCovarianceBlock P R R := by
    funext i j
    have hr (k) : MemLp (fun ω => R ω k) 2 P := hR.hasGaussianLaw.memLp_two.continuousLinearMap_comp
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ)
    change _ = covariance _ _ P
    rw [covariance_eq_sub (hr i) (hr j), ← source_vector_mean_coordinate P R hR.hasGaussianLaw.integrable i,
      show (∫ ω, R ω ∂P) = 0 from hmean]
    simp only [PiLp.zero_apply,zero_mul,sub_zero,Pi.mul_apply]
  have hS : L+D-D-D = S := by dsimp [S]; abel
  have hsym : K.transpose = K := by ext i j; exact covariance_comm _ _
  have hBt : B.transpose = K⁻¹ * C := by rw [show B = C.transpose * K⁻¹ from rfl,
    transpose_mul, Matrix.transpose_nonsing_inv,hsym,transpose_transpose]
  have hKK : B * K = C.transpose := by
    dsimp only [B]; rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul K hinv, Matrix.mul_one]
  have hCB : C.transpose * B.transpose = D := by rw [hBt]; exact (Matrix.mul_assoc _ _ _).symm
  have hXX := centered_outer_mean P X X hg.fst.memLp_two hg.fst.memLp_two hmx
  have hXY := centered_outer_mean P X Y hg.fst.memLp_two hg.snd.memLp_two hmx
  have hYX := centered_outer_mean P Y X hg.snd.memLp_two hg.fst.memLp_two hmy
  have hswap : sourceGaussianCovarianceBlock P Y X = C.transpose := by ext i j; exact covariance_comm _ _
  refine ⟨hex,hi,centered_outer_mean P Y Y hg.snd.memLp_two hg.snd.memLp_two hmy,?_,?_,?_,
    hi.symm.trans (raw.trans (hRR.trans hS.symm)),hS,hRR,?_⟩
  · rw [matrixMean_mul_right, matrixMean_mul_left _ _ _ (integrable_outer_entry hg.fst.memLp_two hg.fst.memLp_two), hXX]
    · exact (congrArg (· * B.transpose) hKK).trans hCB
    · intro i j
      change Integrable (fun ω => ∑ k, B i k * (vecMulVec (X ω).ofLp (X ω).ofLp) k j) P
      exact integrable_finsetSum _ fun k _ => (integrable_outer_entry hg.fst.memLp_two hg.fst.memLp_two k j).const_mul _
  · rw [matrixMean_mul_right _ _ _ (integrable_outer_entry hg.snd.memLp_two hg.fst.memLp_two), hYX, hswap, hCB]
  · exact (matrixMean_mul_left _ _ _ (integrable_outer_entry hg.fst.memLp_two hg.snd.memLp_two)).trans
      (congrArg (B * ·) hXY)
  · filter_upwards [(source_conditional_gaussian_schur_law P X Y hmX hmY hg hinv).2] with x hx
    simpa only [hmx,hmy,sub_zero,zero_add] using hx.1

end ProSto.Gaussian
