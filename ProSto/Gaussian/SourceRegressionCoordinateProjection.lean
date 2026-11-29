import ProSto.Gaussian.SourceConditionalGaussianSchurLaw
import ProSto.Gaussian.VgcovSourceIndependence
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! French lines 748–755. The normal equations identify the orthogonal
projection in the original real L² space onto the predictor-coordinate span. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory InnerProductSpace

namespace ProSto.Gaussian

/-- The original scalar coordinate as a member of the real L² Hilbert space. -/
noncomputable def regressionCoordinateL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin p)} (hg : HasGaussianLaw X P) (i : Fin p) : Lp ℝ 2 P :=
  (hg.memLp_two.continuousLinearMap_comp (EuclideanSpace.proj i :
    EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ)).toLp (fun ω => X ω i)

private theorem centered_coordinate_inner {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin p)} {Y : Ω → EuclideanSpace ℝ (Fin q)}
    (hx : HasGaussianLaw X P) (hy : HasGaussianLaw Y P) (hmx : (∫ ω, X ω ∂P) = 0)
    (i : Fin p) (j : Fin q) :
    inner ℝ (regressionCoordinateL2 hx i) (regressionCoordinateL2 hy j) =
      sourceGaussianCovarianceBlock P X Y i j := by
  let πi := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ)
  have hi : (∫ ω, X ω i ∂P) = 0 := by
    change (∫ ω, πi (X ω) ∂P) = 0
    rw [πi.integral_comp_comm hx.integrable, hmx, map_zero]
  have hxi : MemLp (fun ω => X ω i) 2 P := hx.memLp_two.continuousLinearMap_comp πi
  have hyj : MemLp (fun ω => Y ω j) 2 P := hy.memLp_two.continuousLinearMap_comp
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ)
  apply (real_L2_inner_toLp_eq_integral_product _ _ hxi hyj).trans
  change _ = covariance _ _ P
  rw [covariance_eq_sub hxi hyj, hi, zero_mul, sub_zero]
  rfl

/-- The conditional expectation is the projection on the full measurable
subspace. On its finite predictor span the normal equations have the unique
coefficient column of the source, whose transpose is the regression row. -/
theorem source_gaussian_regression_coordinate_projection {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (hmX : Measurable X) (hg : HasGaussianLaw (fun ω => (X ω,Y ω)) P)
    (hmx : (∫ ω, X ω ∂P) = 0) (hinv : IsUnit (sourceGaussianCovarianceBlock P X X).det)
    (j : Fin q) :
    let x := regressionCoordinateL2 hg.fst
    let y := regressionCoordinateL2 hg.snd j
    let F₀ := Submodule.span ℝ (Set.range x)
    let : FiniteDimensional ℝ F₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
    let K := sourceGaussianCovarianceBlock P X X
    let C := sourceGaussianCovarianceBlock P X Y
    let b := K⁻¹.mulVec (C.col j)
    let z := ∑ i, b i • x i
    F₀ ≤ lpMeas ℝ ℝ (MeasurableSpace.comap X inferInstance) 2 P ∧
      ((condExpL2 ℝ ℝ hmX.comap_le y : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] P[fun ω => Y ω j | MeasurableSpace.comap X inferInstance] ∧
      F₀.starProjection y = z ∧ (⇑z =ᵐ[P] fun ω => ∑ i, b i * X ω i) ∧
      (∀ v ∈ F₀, inner ℝ v z = inner ℝ v y) ∧
      (∀ d : Fin p → ℝ, (∀ i, inner ℝ (x i) (∑ k, d k • x k) = inner ℝ (x i) y) ↔
        K.mulVec d = C.col j) ∧
      (∀ d : Fin p → ℝ, (K.mulVec d = C.col j ↔ d = b)) ∧
      b = (C.transpose * K⁻¹).row j := by
  let x := regressionCoordinateL2 hg.fst
  let y := regressionCoordinateL2 hg.snd j
  let F₀ := Submodule.span ℝ (Set.range x)
  let : FiniteDimensional ℝ F₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let K := sourceGaussianCovarianceBlock P X X
  let C := sourceGaussianCovarianceBlock P X Y
  let b := K⁻¹.mulVec (C.col j)
  let z := ∑ i, b i • x i
  have hnormal : K.mulVec b = C.col j := by
    rw [show b = K⁻¹.mulVec (C.col j) from rfl, mulVec_mulVec, Matrix.mul_nonsing_inv K hinv, one_mulVec]
  have htests (d : Fin p → ℝ) : (∀ i, inner ℝ (x i) (∑ k, d k • x k) = inner ℝ (x i) y) ↔
      K.mulVec d = C.col j := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    simp only [inner_sum, real_inner_smul_right, x, y, centered_coordinate_inner P hg.fst hg.snd hmx,
      centered_coordinate_inner P hg.fst hg.fst hmx, K, C, Matrix.col, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, mul_comm]
  have hpair (i : Fin p) : inner ℝ (x i) z = inner ℝ (x i) y := (htests b).mpr hnormal i
  have hall (v : Lp ℝ 2 P) (hv : v ∈ F₀) : inner ℝ v z = inner ℝ v y := by
    obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
    simp only [sum_inner, real_inner_smul_left, hpair]
  have hproj : F₀.starProjection y = z := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨b,rfl⟩
    · intro v hv
      rw [real_inner_comm, inner_sub_right, hall v hv, sub_self]
  have hSym : K.transpose = K := by ext i k; exact covariance_comm _ _
  have hInvSym : K⁻¹.transpose = K⁻¹ := by rw [Matrix.transpose_nonsing_inv, hSym]
  have hzRep : ⇑z =ᵐ[P] fun ω => ∑ i, b i * X ω i := by
    apply (Lp.coeFn_fun_finsetSum Finset.univ _).trans
    have hterm (i : Fin p) : (fun ω => (b i • x i) ω) =ᵐ[P] fun ω => b i * X ω i := by
      filter_upwards [Lp.coeFn_smul (b i) (x i),
        (hg.fst.memLp_two.continuousLinearMap_comp (EuclideanSpace.proj i :
          EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ)).coeFn_toLp] with ω hs hx
      exact hs.trans (congrArg (b i * ·) hx)
    filter_upwards [ae_all_iff.mpr hterm] with ω hω
    exact Finset.sum_congr rfl fun i _ => hω i
  refine ⟨Submodule.span_le.mpr ?_, ?_, hproj, hzRep, hall, htests, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    apply mem_lpMeas_iff_aestronglyMeasurable.mpr
    have hi : Measurable[MeasurableSpace.comap X inferInstance] (fun ω => X ω i) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).measurable.comp
        (Measurable.of_comap_le le_rfl)
    exact hi.stronglyMeasurable.aestronglyMeasurable.congr (MemLp.coeFn_toLp _).symm
  · exact (hg.snd.memLp_two.continuousLinearMap_comp (EuclideanSpace.proj j :
      EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ)).condExpL2_ae_eq_condExp hmX.comap_le
  · intro d
    refine ⟨fun hd => ?_, fun h => h ▸ hnormal⟩
    change K.mulVec d = C.col j at hd
    change d = b
    have h := congrArg (Matrix.mulVec K⁻¹) hd
    simpa only [mulVec_mulVec, Matrix.nonsing_inv_mul K hinv, one_mulVec] using h
  · have he : (K⁻¹ * C).transpose = C.transpose * K⁻¹ := by rw [transpose_mul, hInvSym]
    rw [← he]
    exact Matrix.col_mul_eq_mulVec_col.symm

end ProSto.Gaussian
