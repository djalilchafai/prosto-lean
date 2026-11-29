import ProSto.Gaussian.AffineStability
import ProSto.Gaussian.VgcovFiniteDimensionalParameters
import ProSto.Gaussian.ConditionalRegressionTransformedCovariance

/-!
# The Gaussian regression residual pair is an affine Gaussian image

Source: `ch-gaussiennes.tex`, proof of `vecteursgaussiens-loi-cond`,
lines 757–760. The source sends the centered jointly Gaussian vector `(X,Y)`
to `(Y - CᵀK⁻¹X, X)`. Here the source vector is encoded on the sum of its
coordinate types and the map is represented by the exact block matrix
`[[-CᵀK⁻¹, I], [I, 0]]`. Gaussianity follows from Mathlib's affine-image
theorem; the companion transformed-covariance module computes its cross block
and residual covariance.

The source covariance matrix and centeredness are not inferred from the law in
this module; they remain the explicit inputs to the covariance adapter below.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- Matrix of the source regression map `(x,y) ↦ (y - CᵀK⁻¹x,x)`, with the
input and output coordinate blocks ordered exactly as in the source. -/
def regressionBlockMatrix
    {p q : ℕ}
    (C : Matrix (Fin p) (Fin q) ℝ) (Kinv : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin q ⊕ Fin p) (Fin p ⊕ Fin q) ℝ :=
  Matrix.fromBlocks (-(C.transpose * Kinv)) (1 : Matrix (Fin q) (Fin q) ℝ)
    (1 : Matrix (Fin p) (Fin p) ℝ) 0

/-- The continuous linear map on Euclidean coordinates representing the
regression transform and then splitting its output into residual and `X`. -/
noncomputable def regressionAffinePairMap
    {p q : ℕ}
    (C : Matrix (Fin p) (Fin q) ℝ) (Kinv : Matrix (Fin p) (Fin p) ℝ) :
    EuclideanSpace ℝ (Fin p ⊕ Fin q) →L[ℝ]
      (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) :=
  (EuclideanSpace.sumEquivProd :
      EuclideanSpace ℝ (Fin q ⊕ Fin p) ≃L[ℝ]
        (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p))).toContinuousLinearMap.comp
    (matrixEuclideanMap (regressionBlockMatrix C Kinv))

/-- Apply the course's regression transformation to a source vector ordered
as `(X,Y)`. -/
noncomputable def regressionResidualPair
    {p q : ℕ}
    (C : Matrix (Fin p) (Fin q) ℝ) (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q)) :
    Ω → EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p) :=
  fun ω => regressionAffinePairMap C Kinv (Z ω)

/-- The transformed coordinates before splitting into the residual and `X`
blocks. -/
noncomputable def regressionResidualCoordinates
    {p q : ℕ}
    (C : Matrix (Fin p) (Fin q) ℝ) (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q)) :
    Ω → EuclideanSpace ℝ (Fin q ⊕ Fin p) :=
  fun ω => matrixEuclideanMap (regressionBlockMatrix C Kinv) (Z ω)

/-- The centered jointly Gaussian source vector remains jointly Gaussian after
the exact regression transform. -/
theorem regressionResidualPair_hasGaussianLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (hZ : HasGaussianLaw Z P)
    (C : Matrix (Fin p) (Fin q) ℝ) (Kinv : Matrix (Fin p) (Fin p) ℝ) :
    HasGaussianLaw (regressionResidualPair C Kinv Z) P := by
  exact hZ.map (regressionAffinePairMap C Kinv)

/-- From the centered Gaussian source vector and its covariance matrix
`[[K,C],[Cᵀ,L]]`, the regression transform is jointly Gaussian and its output
covariance has zero residual/conditioning cross block. The top-left block is
the Schur complement `L-CᵀK⁻¹C`.

The source vector's centeredness and matrix covariance are explicit here; they
are parameters of the source Gaussian pair, not the independence conclusion. -/
theorem regressionResidualCoordinates_covariance
    {p q : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (hZ : HasGaussianLaw Z P)
    (hMean : ∫ z, z ∂P.map Z = WithLp.toLp 2 (0 : Fin p ⊕ Fin q → ℝ))
    (K : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin q) ℝ)
    (L : Matrix (Fin q) (Fin q) ℝ)
    (hCov : ∀ u v : EuclideanSpace ℝ (Fin p ⊕ Fin q),
      covarianceBilin (P.map Z) u v =
        matrixCovarianceBilinear (Matrix.fromBlocks K C C.transpose L)
          u.ofLp v.ofLp)
    (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (hInv : Kinv * K = 1)
    (hInvSymm : Kinv.transpose = Kinv) :
    HasGaussianLaw (regressionResidualCoordinates C Kinv Z) P ∧
      (∀ u v : EuclideanSpace ℝ (Fin q ⊕ Fin p),
        covarianceBilin (P.map (regressionResidualCoordinates C Kinv Z)) u v =
          matrixCovarianceBilinear
            (regressionBlockMatrix C Kinv * Matrix.fromBlocks K C C.transpose L *
              (regressionBlockMatrix C Kinv).transpose) u.ofLp v.ofLp) ∧
      (regressionBlockMatrix C Kinv * Matrix.fromBlocks K C C.transpose L *
        (regressionBlockMatrix C Kinv).transpose).toBlocks₁₂ = 0 ∧
      (regressionBlockMatrix C Kinv * Matrix.fromBlocks K C C.transpose L *
        (regressionBlockMatrix C Kinv).transpose).toBlocks₁₁ =
          L - C.transpose * Kinv * C := by
  let Γ : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ := Matrix.fromBlocks K C C.transpose L
  let T := regressionBlockMatrix C Kinv
  have hParameters :=
    vgcov_affine_finite_parameters hZ (fun _ : Fin p ⊕ Fin q => 0) Γ hMean hCov T 0
  have hGaussian : HasGaussianLaw (regressionResidualCoordinates C Kinv Z) P := by
    change HasGaussianLaw (fun ω => matrixEuclideanMap T (Z ω)) P
    simpa using hParameters.1
  have hCovariance (u v : EuclideanSpace ℝ (Fin q ⊕ Fin p)) :
      covarianceBilin (P.map (regressionResidualCoordinates C Kinv Z)) u v =
        matrixCovarianceBilinear (T * Γ * T.transpose) u.ofLp v.ofLp := by
    change covarianceBilin (P.map (fun ω => matrixEuclideanMap T (Z ω))) u v =
      matrixCovarianceBilinear (T * Γ * T.transpose) u.ofLp v.ofLp
    simpa [Γ] using hParameters.2.2 u v
  have hCross := regressionTransformedCovariance_crossBlock_zero K C L Kinv hInv
  have hResidual :=
    regressionTransformedCovariance_residualBlock K C L Kinv hInv hInvSymm
  refine ⟨hGaussian, ?_, ?_, ?_⟩
  · intro u v
    exact hCovariance u v
  · simpa [T, Γ, regressionBlockMatrix] using hCross
  · simpa [T, Γ, regressionBlockMatrix] using hResidual

end ProSto.Gaussian
