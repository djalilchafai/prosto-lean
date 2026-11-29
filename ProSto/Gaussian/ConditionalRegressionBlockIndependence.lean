import ProSto.Gaussian.ConditionalRegressionAffinePair
import ProSto.Gaussian.VgcovIndependence
import ProSto.Gaussian.ConditionalGaussianResidualIndependence

/-!
# Independence of the transformed regression blocks

Source: `ch-gaussiennes.tex:754–775`. This module converts the affine
residual/conditioning pair to the `Fin 2`-indexed block family used by `vgcov`,
then derives independence from the zero cross block of its covariance.
-/

open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped ProbabilityTheory

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

namespace ProSto.Gaussian

/-- The explicit continuous linear adapter from the product of two blocks to
the dependent `Fin 2`-indexed family. -/
noncomputable def regressionPairToFamilyCLM
    (E : Fin 2 → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    [∀ i, SecondCountableTopology (E i)] [∀ i, CompleteSpace (E i)]
    [FiniteDimensional ℝ (E 0)] [FiniteDimensional ℝ (E 1)] :
    (E 0 × E 1) →L[ℝ] (∀ i, E i) :=
  (LinearEquiv.piFinTwo ℝ E).symm.toContinuousLinearMap

/-- The adapter sends a pair to the corresponding dependent family. -/
@[simp] theorem regressionPairToFamilyCLM_apply
    (E : Fin 2 → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    [∀ i, SecondCountableTopology (E i)] [∀ i, CompleteSpace (E i)]
    [FiniteDimensional ℝ (E 0)] [FiniteDimensional ℝ (E 1)]
    (z : E 0 × E 1) :
    regressionPairToFamilyCLM E z = (LinearEquiv.piFinTwo ℝ E).symm z := by
  rfl

/-- A zero upper-right matrix block annihilates the bilinear covariance between
vectors supported in the first and second coordinate blocks. -/
theorem matrixCovarianceBilinear_leftRight_eq_zero
    {p q : ℕ} (M : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ)
    (hM : M.toBlocks₁₂ = 0) (u : Fin q → ℝ) (v : Fin p → ℝ) :
    matrixCovarianceBilinear M (Sum.elim u 0) (Sum.elim 0 v) = 0 := by
  have hEntry (i : Fin q) (j : Fin p) : M (Sum.inl i) (Sum.inr j) = 0 := by
    have h := congrFun (congrFun hM i) j
    simpa [Matrix.toBlocks₁₂] using h
  simp [matrixCovarianceBilinear, Matrix.mulVec, dotProduct, hEntry]


/-- The first-block inner product is represented in the coordinate sum by
extension by zero on the second block. -/
theorem inner_sumEquivProd_fst
    {p q : ℕ} (u : EuclideanSpace ℝ (Fin q))
    (x : EuclideanSpace ℝ (Fin q ⊕ Fin p)) :
    inner ℝ (WithLp.toLp 2 (Sum.elim u.ofLp 0)) x =
      inner ℝ u (EuclideanSpace.sumEquivProd x).1 := by
  simp [EuclideanSpace.sumEquivProd, PiLp.inner_apply, RCLike.inner_apply]

/-- The second-block inner product is represented in the coordinate sum by
extension by zero on the first block. -/
theorem inner_sumEquivProd_snd
    {p q : ℕ} (v : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin q ⊕ Fin p)) :
    inner ℝ (WithLp.toLp 2 (Sum.elim (0 : Fin q → ℝ) v.ofLp)) x =
      inner ℝ v (EuclideanSpace.sumEquivProd x).2 := by
  simp [EuclideanSpace.sumEquivProd, PiLp.inner_apply, RCLike.inner_apply]

/-- The affine regression pair has independent residual and conditioning
blocks when the source vector is centered, its covariance is the displayed
block matrix, and the inverse identities used in the source matrix
calculation hold. Independence is derived by transporting the pair to the
`Fin 2` block family and applying `vgcov_two_blocks` to the zero cross block. -/
theorem regressionAffinePair_independent_of_sourceCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q : ℕ}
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
    IndepFun (fun ω => (regressionResidualPair C Kinv Z ω).1)
      (fun ω => (regressionResidualPair C Kinv Z ω).2) P := by
  let pair := regressionResidualPair C Kinv Z
  let E : Fin 2 → Type := fun i =>
    EuclideanSpace ℝ (Fin ((Fin.cons q (fun _ : Fin 1 => p) : Fin 2 → ℕ) i))
  let blocks : ∀ i, Ω → E i := fun i ω => regressionPairToFamilyCLM E (pair ω) i
  have hPairGaussian : HasGaussianLaw pair P :=
    regressionResidualPair_hasGaussianLaw Z hZ C Kinv
  have hBlocksGaussian : HasGaussianLaw (fun ω i => blocks i ω) P := by
    have h := hPairGaussian.map (regressionPairToFamilyCLM E)
    change HasGaussianLaw (fun ω => regressionPairToFamilyCLM E (pair ω)) P at h
    simpa [blocks] using h
  have hOutput := regressionResidualCoordinates_covariance
    Z hZ hMean K C L hCov Kinv hInv hInvSymm
  haveI : IsProbabilityMeasure P := hOutput.1.isProbabilityMeasure
  have hMem : MemLp id 2 (P.map (regressionResidualCoordinates C Kinv Z)) :=
    hOutput.1.isGaussian_map.memLp_two_id
  have hCross : ∀ (L₁ : StrongDual ℝ (E 0)) (L₂ : StrongDual ℝ (E 1)),
      covariance (fun ω => L₁ (blocks 0 ω)) (fun ω => L₂ (blocks 1 ω)) P = 0 := by
    intro L₁ L₂
    let u : EuclideanSpace ℝ (Fin q) := (toDual ℝ _).symm L₁
    let v : EuclideanSpace ℝ (Fin p) := (toDual ℝ _).symm L₂
    let u' : EuclideanSpace ℝ (Fin q ⊕ Fin p) := WithLp.toLp 2 (Sum.elim u.ofLp 0)
    let v' : EuclideanSpace ℝ (Fin q ⊕ Fin p) := WithLp.toLp 2 (Sum.elim (0 : Fin q → ℝ) v.ofLp)
    have hFunctions₁ : (fun ω => L₁ (blocks 0 ω)) =
        fun ω => inner ℝ u' (regressionResidualCoordinates C Kinv Z ω) := by
      funext ω
      rw [show blocks 0 ω = (pair ω).1 by simp [blocks, regressionPairToFamilyCLM]]
      rw [show pair ω = EuclideanSpace.sumEquivProd
          (regressionResidualCoordinates C Kinv Z ω) by
        simp [pair, regressionResidualPair, regressionAffinePairMap,
          regressionResidualCoordinates, EuclideanSpace.sumEquivProd]]
      calc
        L₁ ((EuclideanSpace.sumEquivProd
            (regressionResidualCoordinates C Kinv Z ω)).1) =
            (toDual ℝ _ u) ((EuclideanSpace.sumEquivProd
              (regressionResidualCoordinates C Kinv Z ω)).1) := by
                rw [(toDual ℝ _).apply_symm_apply]
                rfl
        _ = inner ℝ u ((EuclideanSpace.sumEquivProd
            (regressionResidualCoordinates C Kinv Z ω)).1) := toDual_apply_apply
        _ = _ := (inner_sumEquivProd_fst u
          (regressionResidualCoordinates C Kinv Z ω)).symm
    have hFunctions₂ : (fun ω => L₂ (blocks 1 ω)) =
        fun ω => inner ℝ v' (regressionResidualCoordinates C Kinv Z ω) := by
      funext ω
      rw [show blocks 1 ω = (pair ω).2 by simp [blocks, regressionPairToFamilyCLM]]
      rw [show pair ω = EuclideanSpace.sumEquivProd
          (regressionResidualCoordinates C Kinv Z ω) by
        simp [pair, regressionResidualPair, regressionAffinePairMap,
          regressionResidualCoordinates, EuclideanSpace.sumEquivProd]]
      calc
        L₂ ((EuclideanSpace.sumEquivProd
            (regressionResidualCoordinates C Kinv Z ω)).2) =
            (toDual ℝ _ v) ((EuclideanSpace.sumEquivProd
              (regressionResidualCoordinates C Kinv Z ω)).2) := by
                rw [(toDual ℝ _).apply_symm_apply]
                rfl
        _ = inner ℝ v ((EuclideanSpace.sumEquivProd
            (regressionResidualCoordinates C Kinv Z ω)).2) := toDual_apply_apply
        _ = _ := (inner_sumEquivProd_snd v
          (regressionResidualCoordinates C Kinv Z ω)).symm
    rw [hFunctions₁, hFunctions₂]
    rw [← covariance_map_fun
      (X := fun x : EuclideanSpace ℝ (Fin q ⊕ Fin p) => inner ℝ u' x)
      (Y := fun x : EuclideanSpace ℝ (Fin q ⊕ Fin p) => inner ℝ v' x)
      (by fun_prop) (by fun_prop) hOutput.1.aemeasurable]
    rw [← covarianceBilin_apply_eq_cov hMem u' v']
    rw [hOutput.2.1 u' v']
    exact matrixCovarianceBilinear_leftRight_eq_zero _ hOutput.2.2.1 u.ofLp v.ofLp
  have hIndependentFamily : iIndepFun blocks P :=
    (vgcov_two_blocks hBlocksGaussian).2 hCross
  exact hIndependentFamily.indepFun (by decide : (0 : Fin 2) ≠ 1)

/-- The centered source regression residual has conditional mean zero given
its conditioning block. Centeredness and integrability of the residual are
derived from the source vector and the linear regression map. -/
theorem regressionAffinePair_condExp_eq_zero_of_sourceCovariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q : ℕ}
    (Z : Ω → EuclideanSpace ℝ (Fin p ⊕ Fin q))
    (hZ : HasGaussianLaw Z P) (hMeasZ : Measurable Z)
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
    P[(fun ω => (regressionResidualPair C Kinv Z ω).1) |
      MeasurableSpace.comap (fun ω => (regressionResidualPair C Kinv Z ω).2)
        inferInstance] =ᵐ[P] fun _ => 0 := by
  let R := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin q))
    (EuclideanSpace ℝ (Fin p))).comp (regressionAffinePairMap C Kinv)
  let X := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin q))
    (EuclideanSpace ℝ (Fin p))).comp (regressionAffinePairMap C Kinv)
  have hR : Measurable (fun ω => R (Z ω)) := R.measurable.comp hMeasZ
  have hX : Measurable (fun ω => X (Z ω)) := X.measurable.comp hMeasZ
  have hSourceMean : ∫ ω, Z ω ∂P = 0 := by
    calc
      (∫ ω, Z ω ∂P) = ∫ z, z ∂P.map Z :=
        (integral_map hZ.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = 0 := hMean
  have hResidualMean : ∫ ω, R (Z ω) ∂P = 0 := by
    rw [R.integral_comp_comm hZ.integrable, hSourceMean, map_zero]
  have hIndependent := regressionAffinePair_independent_of_sourceCovariance
    Z hZ hMean K C L hCov Kinv hInv hInvSymm
  haveI : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  exact independent_centered_condExp_eq_zero hR.comap_le hX.comap_le
    (fun ω => R (Z ω)) (comap_measurable _).stronglyMeasurable
    ((IndepFun_iff_Indep _ _ P).mp hIndependent)
    (hZ.map R).integrable hResidualMean

end ProSto.Gaussian
