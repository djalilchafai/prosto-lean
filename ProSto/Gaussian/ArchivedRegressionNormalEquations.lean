import ProSto.Gaussian.SourceSingularGaussianConditionalLaw
import ProSto.Gaussian.SourceVectorCovarianceMatrixMoments

/-! Archived French lines 822–828. Orthogonality of the affine predictor itself
fails for a singular Gaussian predictor. The corrected affine normal equations
determine the conditional expectation even when coefficients are nonunique. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory InnerProductSpace
noncomputable section
namespace ProSto.Gaussian

/-- In the centered Gaussian model X=(Z,Z), Y=Z, the true conditional mean
cannot satisfy the printed orthogonality equations for any affine coefficients. -/
theorem archived_regression_predictor_orthogonality_false :
    let P := gaussianReal 0 1
    let X := fun z : ℝ => WithLp.toLp 2 (fun _ : Fin 2 => z)
    let Y := id (α := ℝ)
    HasGaussianLaw (fun z => (X z,Y z)) P ∧
      (∫ z, X z ∂P) = 0 ∧ (∫ z, Y z ∂P) = 0 ∧
      (sourceGaussianCovarianceBlock P X X).det = 0 ∧
      P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] Y ∧
      ¬ ∃ (a : ℝ) (b : Fin 2 → ℝ),
        (fun z => a + b ⬝ᵥ (X z).ofLp) =ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance] ∧
        ∀ i, (∫ z, (a + b ⬝ᵥ (X z).ofLp) * X z i ∂P) = 0 := by
  let P := gaussianReal 0 1
  let X := fun z : ℝ => WithLp.toLp 2 (fun _ : Fin 2 => z)
  let F := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun _ : Fin 2 => ContinuousLinearMap.id ℝ ℝ))
  have hX : Measurable X := F.measurable
  have hG := (IsGaussian.hasGaussianLaw_id (μ := P)).map (F.prod (ContinuousLinearMap.id ℝ ℝ))
  have hm : (∫ z, X z ∂P) = 0 := by
    change (∫ z, F (id z) ∂P) = 0
    rw [F.integral_comp_comm IsGaussian.hasGaussianLaw_id.integrable]
    change F (∫ z, z ∂gaussianReal 0 1) = 0
    rw [integral_id_gaussianReal,map_zero]
  have hmeas : Measurable[MeasurableSpace.comap X inferInstance] (id : ℝ → ℝ) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).measurable.comp (comap_measurable X)
  have hce : P[id | MeasurableSpace.comap X inferInstance] = (id : ℝ → ℝ) :=
    condExp_of_stronglyMeasurable hX.comap_le hmeas.stronglyMeasurable IsGaussian.hasGaussianLaw_id.integrable
  have h2 : (∫ z : ℝ, z*z ∂P) = 1 := by
    have h := variance_eq_integral (μ := gaussianReal 0 1) (X := id) measurable_id'.aemeasurable
    rw [variance_id_gaussianReal] at h
    simpa [P,integral_id_gaussianReal,pow_two] using h.symm
  refine ⟨hG,hm,integral_id_gaussianReal,Matrix.det_zero_of_row_eq (show (0 : Fin 2) ≠ 1 by decide) rfl,
    Filter.EventuallyEq.of_eq hce,?_⟩
  rintro ⟨a,b,he,ho⟩
  have hp := he.trans (Filter.EventuallyEq.of_eq hce)
  have hprod : (∫ z, (a + b ⬝ᵥ (X z).ofLp) * X z 0 ∂P) = 1 :=
    (integral_congr_ae (hp.mono (fun z hz => congrArg (· * z) hz))).trans h2
  exact zero_ne_one ((ho 0).symm.trans hprod)

/-- Corrected centered normal equations with intercept: Kb=Cⱼ always has a
solution. Every solution gives the same conditional-mean coordinate almost
surely with intercept E[Yⱼ]−bᵀE[X], even when K is singular. -/
theorem archived_regression_corrected_normal_equations
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (hmX : Measurable X) (hmY : Measurable Y) (hg : HasGaussianLaw (fun ω => (X ω,Y ω)) P)
    (j : Fin q) :
    let K := sourceGaussianCovarianceBlock P X X
    let C := sourceGaussianCovarianceBlock P X Y
    let mx := ∫ ω, X ω ∂P
    let my := ∫ ω, Y ω ∂P
    (∃ b : Fin p → ℝ, K.mulVec b = C.col j) ∧
      ∀ b : Fin p → ℝ, K.mulVec b = C.col j →
        P[fun ω => Y ω j | MeasurableSpace.comap X inferInstance] =ᵐ[P]
          fun ω => (my j - b ⬝ᵥ mx.ofLp) + b ⬝ᵥ (X ω).ofLp := by
  let K := sourceGaussianCovarianceBlock P X X
  let C := sourceGaussianCovarianceBlock P X Y
  let G := covariancePseudoinverse K
  let mX := ∫ ω, X ω ∂P
  let mY := ∫ ω, Y ω ∂P
  let d := (G*C).col j
  have hKsym : K.IsHermitian := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
    ext i k; exact covariance_comm _ _
  have hG : G.transpose = G := (covariancePseudoinverse_properties K hKsym).1
  have hKG := (source_gaussian_pseudoinverse_cross_covariance P X Y hg.fst.memLp_two hg.snd.memLp_two).2
  have hd : K.mulVec d = C.col j := by
    rw [show d = (G*C).col j from rfl,← col_mul_eq_mulVec_col,← Matrix.mul_assoc,hKG]
  refine ⟨⟨d,hd⟩,?_⟩
  intro b hb
  have hn : K.mulVec (b-d) = 0 := by rw [mulVec_sub,hb,hd,sub_self]
  have hz := (source_gaussian_covariance_kernel_annihilation P X Y hg.fst.memLp_two hg.snd.memLp_two
    (b-d) hn).2.2.1
  have hrow : (C.transpose*G).row j = d := by
    change ((C.transpose*G).transpose).col j = _
    simp only [transpose_mul,hG,transpose_transpose,d]
  let π := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ)
  have hce := (source_singular_gaussian_conditional_law P X Y hmX hmY hg).2.2.1
  filter_upwards [hce,π.comp_condExp_comm (m := MeasurableSpace.comap X inferInstance)
    hg.snd.integrable,hz] with ω hc he h0
  have h := he.symm.trans (congrArg π hc)
  change _ = mY j + (C.transpose*G).row j ⬝ᵥ (X ω - mX).ofLp at h
  rw [hrow] at h
  change (b-d) ⬝ᵥ ((X ω).ofLp - mX.ofLp) = 0 at h0
  rw [sub_dotProduct,sub_eq_zero] at h0
  rw [show (X ω - mX).ofLp = (X ω).ofLp - mX.ofLp from rfl,← h0,dotProduct_sub] at h
  exact h.trans (by ring)

/-- For every solution of the corrected equations, the response minus the
affine predictor is orthogonal to the constant and every predictor coordinate. -/
theorem archived_regression_corrected_residual_orthogonality
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (hmX : Measurable X) (hmY : Measurable Y) (hg : HasGaussianLaw (fun ω => (X ω,Y ω)) P)
    (j : Fin q) (b : Fin p → ℝ)
    (hb : (sourceGaussianCovarianceBlock P X X).mulVec b = (sourceGaussianCovarianceBlock P X Y).col j) :
    let mx := ∫ ω, X ω ∂P
    let my := ∫ ω, Y ω ∂P
    let r := fun ω => Y ω j - ((my j - b ⬝ᵥ mx.ofLp) + b ⬝ᵥ (X ω).ofLp)
    (∫ ω, r ω ∂P) = 0 ∧ ∀ i, (∫ ω, r ω * X ω i ∂P) = 0 := by
  let mx := ∫ ω, X ω ∂P
  let my := ∫ ω, Y ω ∂P
  let K := sourceGaussianCovarianceBlock P X X
  let C := sourceGaussianCovarianceBlock P X Y
  let A := regressionCoefficient C (covariancePseudoinverse K)
  let R := fun ω => Y ω - my - A (X ω - mx)
  let r := fun ω => Y ω j - ((my j - b ⬝ᵥ mx.ofLp) + b ⬝ᵥ (X ω).ofLp)
  let π := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ)
  obtain ⟨_,hR,_,hRX,_⟩ := source_singular_gaussian_regression_residual P X Y hmX hmY hg
  have hmean : (∫ ω, R ω ∂P) = 0 := hR.integral_eq.trans integral_id_multivariateGaussian
  have hmean_j : (∫ ω, R ω j ∂P) = 0 := by
    rw [← source_vector_mean_coordinate P R hR.hasGaussianLaw.integrable j,hmean]
    rfl
  have hc := (source_singular_gaussian_conditional_law P X Y hmX hmY hg).2.2.1
  have hbce := (archived_regression_corrected_normal_equations P X Y hmX hmY hg j).2 b hb
  have he : r =ᵐ[P] fun ω => R ω j := by
    filter_upwards [hc,hbce,π.comp_condExp_comm (m := MeasurableSpace.comap X inferInstance)
      hg.snd.integrable] with ω hv hp hπ
    have h := (hp.symm.trans hπ.symm).trans (congrArg π hv)
    change (my j - b ⬝ᵥ mx.ofLp) + b ⬝ᵥ (X ω).ofLp = my j + A (X ω - mx) j at h
    change Y ω j - _ = (Y ω j - my j) - A (X ω - mx) j
    rw [h]
    ring
  refine ⟨(integral_congr_ae he).trans hmean_j,?_⟩
  intro i
  have hcov : covariance (fun ω => R ω j) (fun ω => X ω i) P = 0 :=
    congrFun (congrFun hRX j) i
  have hr : MemLp (fun ω => R ω j) 2 P := hR.hasGaussianLaw.memLp_two.continuousLinearMap_comp π
  have hx : MemLp (fun ω => X ω i) 2 P := hg.fst.memLp_two.continuousLinearMap_comp
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ)
  rw [covariance_eq_sub hr hx,hmean_j,zero_mul,sub_zero] at hcov
  exact (integral_congr_ae (he.mono fun ω e => congrArg (· * X ω i) e)).trans hcov

end ProSto.Gaussian
