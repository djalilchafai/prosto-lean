import ProSto.Gaussian.SourceCovariancePseudoinverseIdentity
import ProSto.Gaussian.GvecSourceGaussianLimit

/-! French lines 738–742. The spectral regression residual for an arbitrary
joint Gaussian pair has the Schur covariance and is independent of the predictor. -/

open MeasureTheory ProbabilityTheory Matrix

namespace ProSto.Gaussian

private theorem covariance_block_swap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {p q : ℕ} (U : Ω → EuclideanSpace ℝ (Fin p)) (V : Ω → EuclideanSpace ℝ (Fin q)) :
    (sourceGaussianCovarianceBlock P U V).transpose = sourceGaussianCovarianceBlock P V U := by
  ext i j
  exact covariance_comm _ _

private theorem covariance_block_residual {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {p q n : ℕ} (X : Ω → EuclideanSpace ℝ (Fin p))
    (Y : Ω → EuclideanSpace ℝ (Fin q)) (W : Ω → EuclideanSpace ℝ (Fin n))
    (hx : MemLp X 2 P) (hy : MemLp Y 2 P) (hw : MemLp W 2 P)
    (B : Matrix (Fin q) (Fin p) ℝ) (b : EuclideanSpace ℝ (Fin q)) :
    sourceGaussianCovarianceBlock P (fun ω => Y ω - matrixEuclideanMap B (X ω) - b) W =
      sourceGaussianCovarianceBlock P Y W - B * sourceGaussianCovarianceBlock P X W := by
  ext i j
  have hxi (k : Fin p) : MemLp (fun ω => X ω k) 2 P :=
    hx.continuousLinearMap_comp (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ)
  have hyi : MemLp (fun ω => Y ω i) 2 P :=
    hy.continuousLinearMap_comp (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ)
  have hwj : MemLp (fun ω => W ω j) 2 P :=
    hw.continuousLinearMap_comp (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  let z := fun (k : Fin p) ω => B i k * X ω k
  have hzi (k) : MemLp (z k) 2 P := (hxi k).const_mul _
  have hsum := memLp_finsetSum Finset.univ (fun k _ => hzi k)
  change covariance (fun ω => Y ω i - (matrixEuclideanMap B (X ω)).ofLp i - b i)
    (fun ω => W ω j) P = _
  simp only [matrixEuclideanMap_apply_ofLp]
  change covariance (fun ω => (Y ω i - ∑ k, z k ω) - b i) (fun ω => W ω j) P = _
  have hint : Integrable (fun ω => Y ω i - ∑ k, z k ω) P := (hyi.sub hsum).integrable (by norm_num)
  rw [covariance_sub_const_left hint, covariance_fun_sub_left hyi hsum hwj,
    covariance_fun_sum_left hzi hwj]
  simp only [z, covariance_const_mul_left, sourceGaussianCovarianceBlock, Matrix.mul_apply, Matrix.sub_apply]

/-- The actual residual has centered Gaussian law with the generalized Schur
covariance, zero cross-covariance, and independence on the original space. -/
theorem source_singular_gaussian_regression_residual {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ} (X : Ω → EuclideanSpace ℝ (Fin p))
    (Y : Ω → EuclideanSpace ℝ (Fin q)) (hmX : Measurable X) (hmY : Measurable Y)
    (hg : HasGaussianLaw (fun ω => (X ω, Y ω)) P) :
    let K := sourceGaussianCovarianceBlock P X X
    let C := sourceGaussianCovarianceBlock P X Y
    let L := sourceGaussianCovarianceBlock P Y Y
    let G := covariancePseudoinverse K
    let S := L - C.transpose * G * C
    let R := fun ω => Y ω - (∫ z, Y z ∂P) - regressionCoefficient C G (X ω - ∫ z, X z ∂P)
    S.PosSemidef ∧ HasLaw R (multivariateGaussian 0 S) P ∧
      sourceGaussianCovarianceBlock P R R = S ∧ sourceGaussianCovarianceBlock P R X = 0 ∧
      IndepFun R X P := by
  let K := sourceGaussianCovarianceBlock P X X
  let C := sourceGaussianCovarianceBlock P X Y
  let L := sourceGaussianCovarianceBlock P Y Y
  let G := covariancePseudoinverse K
  let B := C.transpose * G
  let A := matrixEuclideanMap B
  let mx := ∫ ω, X ω ∂P
  let my := ∫ ω, Y ω ∂P
  let b := my - A mx
  let R := fun ω => Y ω - my - A (X ω - mx)
  let S := L - B * C
  have hR (ω) : R ω = Y ω - A (X ω) - b := by dsimp [R,b]; rw [map_sub]; abel
  let xproj := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))
  let yproj := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))
  let T := (yproj - A.comp xproj).prod xproj
  have hpair : HasGaussianLaw (fun ω => (R ω, X ω)) P := by
    apply (affine_image_hasGaussianLaw hg T (-b, 0)).congr
    exact Filter.Eventually.of_forall fun ω => Prod.ext (by change -b + (Y ω - A (X ω)) = R ω; rw [hR]; abel)
      (by change 0 + X ω = X ω; simp)
  have hmR : Measurable R := by dsimp [R]; fun_prop
  have hmean : (∫ ω, R ω ∂P) = 0 := by
    rw [show R = fun ω => Y ω - A (X ω) - b from funext hR]
    have hint : Integrable (fun ω => Y ω - A (X ω)) P := hg.snd.integrable.sub (A.integrable_comp hg.fst.integrable)
    rw [integral_sub hint (integrable_const b),
      integral_sub hg.snd.integrable (A.integrable_comp hg.fst.integrable),
      A.integral_comp_comm hg.fst.integrable, integral_const]
    simp [b,mx,my]
  have hKsym : K.transpose = K := covariance_block_swap P X X
  have hGsym : G.transpose = G := (covariancePseudoinverse_properties K
    (by simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hKsym)).1
  have hKC : K * G * C = C :=
    (source_gaussian_pseudoinverse_cross_covariance P X Y hg.fst.memLp_two hg.snd.memLp_two).2
  have hBK : B * K = C.transpose := by
    have h := congrArg Matrix.transpose hKC
    simpa only [transpose_mul,hGsym,hKsym,Matrix.mul_assoc,B] using h
  have hblock {n : ℕ} (W : Ω → EuclideanSpace ℝ (Fin n)) (hw : MemLp W 2 P) :
      sourceGaussianCovarianceBlock P R W =
        sourceGaussianCovarianceBlock P Y W - B * sourceGaussianCovarianceBlock P X W := by
    rw [show R = fun ω => Y ω - A (X ω) - b from funext hR]
    exact covariance_block_residual P X Y W hg.fst.memLp_two hg.snd.memLp_two hw B b
  have hRX : sourceGaussianCovarianceBlock P R X = 0 := by
    rw [hblock X hg.fst.memLp_two, ← covariance_block_swap P X Y]
    change C.transpose - B * K = 0
    rw [hBK,sub_self]
  have hRY : sourceGaussianCovarianceBlock P R Y = S := hblock Y hg.snd.memLp_two
  have hRR : sourceGaussianCovarianceBlock P R R = S := by
    rw [hblock R hpair.fst.memLp_two, ← covariance_block_swap P R X, hRX, transpose_zero,
      Matrix.mul_zero, sub_zero, ← covariance_block_swap P R Y, hRY]
    simp only [S,B,transpose_sub,transpose_mul,transpose_transpose,hGsym,Matrix.mul_assoc,
      show L.transpose = L from covariance_block_swap P Y Y]
  have hFull := gvec_gaussian_actual_law R hmR hpair.fst
  change GaussianCharacteristicParameters (P.map R) (∫ ω, R ω ∂P) (sourceGaussianCovarianceBlock P R R) ∧
    P.map R = multivariateGaussian (∫ ω, R ω ∂P) (sourceGaussianCovarianceBlock P R R) at hFull
  rw [hmean, hRR] at hFull
  refine ⟨hFull.1.1, ⟨hmR.aemeasurable,hFull.2⟩, hRR,hRX,?_⟩
  let eqv (d : ℕ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have hpi := hpair.map_equiv_fun ((eqv q).prodCongr (eqv p))
  have hind := (gaussian_pair_indep_iff_coordinate_covariance_zero
    (fun ω => (R ω).ofLp) (fun ω => (X ω).ofLp) hpi).2
      (fun i j => congrFun (congrFun hRX i) j)
  exact hind.comp (eqv q).symm.continuous.measurable (eqv p).symm.continuous.measurable

end ProSto.Gaussian
