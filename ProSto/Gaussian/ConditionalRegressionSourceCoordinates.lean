import ProSto.Gaussian.ConditionalRegressionBlockIndependence

/-!
# Regression in the original conditioning and response coordinates

Source: `ch-gaussiennes.tex:750–775`. The residual pair constructed by the
block matrix is identified with `(Y-CᵀK⁻¹X,X)`. The zero conditional mean of
the residual then gives the displayed conditional expectation of `Y`.
-/

open MeasureTheory ProbabilityTheory

set_option linter.style.haveILetI false

namespace ProSto.Gaussian

/-- The conditioning coordinates of the source vector. -/
noncomputable def regressionSourceX {Ω : Type*} {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q)) : Ω → EuclideanSpace ℝ (Fin p) :=
  fun ω => (EuclideanSpace.sumEquivProd (Z ω)).1

/-- The response coordinates of the source vector. -/
noncomputable def regressionSourceY {Ω : Type*} {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q)) : Ω → EuclideanSpace ℝ (Fin q) :=
  fun ω => (EuclideanSpace.sumEquivProd (Z ω)).2

/-- The source regression coefficient as a continuous linear map. -/
noncomputable def regressionCoefficient {p q : ℕ}
    (C : Matrix (Fin p) (Fin q) ℝ) (Kinv : Matrix (Fin p) (Fin p) ℝ) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin q) :=
  matrixEuclideanMap (C.transpose * Kinv)

/-- The block-matrix construction is exactly the source residual and `X`. -/
theorem regressionResidualPair_eq_source {Ω : Type*} {p q : ℕ}
    (C : Matrix (Fin p) (Fin q) ℝ) (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q)) (ω : Ω) :
    regressionResidualPair C Kinv Z ω =
      (regressionSourceY Z ω - regressionCoefficient C Kinv (regressionSourceX Z ω),
        regressionSourceX Z ω) := by
  apply Prod.ext
  · apply WithLp.ofLp_injective
    ext i
    simp [regressionResidualPair, regressionAffinePairMap, regressionBlockMatrix,
      regressionSourceX, regressionSourceY, regressionCoefficient,
      EuclideanSpace.sumEquivProd, matrixEuclideanMap_apply_ofLp,
      Matrix.mulVec, dotProduct, sub_eq_add_neg, neg_mul, Matrix.one_apply, add_comm]
  · apply WithLp.ofLp_injective
    ext i
    simp [regressionResidualPair, regressionAffinePairMap, regressionBlockMatrix,
      regressionSourceX, EuclideanSpace.sumEquivProd,
      matrixEuclideanMap_apply_ofLp, Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- Centered Gaussian regression in the original response coordinates, with
all covariance/inverse contracts explicit. The conditional expectation is
obtained from the residual, rather than assumed as a contract. -/
theorem regressionSource_condExp_response
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (hZ : HasGaussianLaw Z P) (hMeasZ : Measurable Z)
    (hMean : ∫ z, z ∂P.map Z = WithLp.toLp 2 (0 : Fin p ⊕ Fin q → ℝ))
    (K : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin q) ℝ) (L : Matrix (Fin q) (Fin q) ℝ)
    (hCov : ∀ u v : EuclideanSpace ℝ (Fin p ⊕ Fin q),
      covarianceBilin (P.map Z) u v =
        matrixCovarianceBilinear (Matrix.fromBlocks K C C.transpose L) u.ofLp v.ofLp)
    (Kinv : Matrix (Fin p) (Fin p) ℝ)
    (hInv : Kinv * K = 1) (hInvSymm : Kinv.transpose = Kinv) :
    P[regressionSourceY Z | MeasurableSpace.comap (regressionSourceX Z) inferInstance] =ᵐ[P]
      fun ω => regressionCoefficient C Kinv (regressionSourceX Z ω) := by
  haveI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  let A := regressionCoefficient C Kinv
  let X := regressionSourceX Z
  let Y := regressionSourceY Z
  let R := fun ω => (regressionResidualPair C Kinv Z ω).1
  have hPair : regressionResidualPair C Kinv Z = fun ω => (Y ω - A (X ω), X ω) :=
    funext (regressionResidualPair_eq_source C Kinv Z)
  have hX : Measurable X := by
    have hSplit : Measurable (fun ω =>
        (EuclideanSpace.sumEquivProd (Z ω) :
          EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) := by
      exact (EuclideanSpace.sumEquivProd :
        EuclideanSpace ℝ (Fin p ⊕ Fin q) ≃L[ℝ]
          EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)).continuous.measurable.comp hMeasZ
    exact measurable_fst.comp hSplit
  have hRint : Integrable R P :=
    ((regressionResidualPair_hasGaussianLaw Z hZ C Kinv).fst).integrable
  have hAXint : Integrable (fun ω => A (X ω)) P :=
    (hZ.map (A.comp ((ContinuousLinearMap.fst ℝ _ _).comp
      EuclideanSpace.sumEquivProd.toContinuousLinearMap))).integrable
  have hAXmeas : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω => A (X ω)) :=
    (A.measurable.comp (comap_measurable X)).stronglyMeasurable
  have hRzero := regressionAffinePair_condExp_eq_zero_of_sourceCovariance
    Z hZ hMeasZ hMean K C L hCov Kinv hInv hInvSymm
  have hRzero' : P[R | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun _ => 0 := by
    simpa only [hPair, R, Function.comp_def] using hRzero
  have hYeq : Y = fun ω => R ω + A (X ω) := by
    funext ω
    dsimp [R]
    rw [congrFun hPair ω]
    simp
  change P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω => A (X ω)
  rw [hYeq]
  filter_upwards [condExp_add hRint hAXint (m := MeasurableSpace.comap X inferInstance), hRzero',
    (Filter.Eventually.of_forall (congrFun
      (condExp_of_stronglyMeasurable hX.comap_le hAXmeas hAXint)))] with ω hadd hzero hAX
  change P[R + (fun ω => A (X ω)) | MeasurableSpace.comap X inferInstance] ω = _
  rw [hadd]
  change P[R | MeasurableSpace.comap X inferInstance] ω +
    P[(fun ω => A (X ω)) | MeasurableSpace.comap X inferInstance] ω = _
  rw [hzero, hAX, zero_add]

end ProSto.Gaussian
