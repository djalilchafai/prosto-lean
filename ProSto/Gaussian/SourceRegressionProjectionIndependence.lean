import ProSto.Gaussian.SourceRegressionCoordinateProjection

/-! French lines 755–764. Independence of the centered coordinate residual
upgrades the finite-span predictor to the full conditional expectation. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory InnerProductSpace

namespace ProSto.Gaussian

/-- In the centered Gaussian case, the finite-span L² projector is the full
conditional-expectation projector. Its coordinate residual is independent of X
and orthogonal to every σ(X)-measurable square-integrable test. -/
theorem source_gaussian_regression_projection_independence
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (hmX : Measurable X) (hmY : Measurable Y) (hg : HasGaussianLaw (fun ω => (X ω,Y ω)) P)
    (hmx : (∫ ω, X ω ∂P) = 0) (hmy : (∫ ω, Y ω ∂P) = 0)
    (hinv : IsUnit (sourceGaussianCovarianceBlock P X X).det) (j : Fin q) :
    let x := regressionCoordinateL2 hg.fst
    let y := regressionCoordinateL2 hg.snd j
    let F₀ := Submodule.span ℝ (Set.range x)
    let : FiniteDimensional ℝ F₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
    let z := F₀.starProjection y
    let K := sourceGaussianCovarianceBlock P X X
    let C := sourceGaussianCovarianceBlock P X Y
    let b := K⁻¹.mulVec (C.col j)
    let D := fun ω => Y ω j - ∑ i, b i * X ω i
    (D =ᵐ[P] fun ω => Y ω j - z ω) ∧
      HasGaussianLaw (fun ω => (D ω,X ω)) P ∧ (∫ ω, D ω ∂P) = 0 ∧
      (∀ i, inner ℝ (y-z) (x i) = 0) ∧ IndepFun D X P ∧
      P[D | MeasurableSpace.comap X inferInstance] =ᵐ[P] (fun _ => 0) ∧
      (condExpL2 ℝ ℝ hmX.comap_le y : Lp ℝ 2 P) = z ∧
      (P[fun ω => Y ω j | MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun ω => ∑ i, b i * X ω i) ∧
      ∀ v ∈ lpMeas ℝ ℝ (MeasurableSpace.comap X inferInstance) 2 P, inner ℝ (y-z) v = 0 := by
  let x := regressionCoordinateL2 hg.fst
  let y := regressionCoordinateL2 hg.snd j
  let F₀ := Submodule.span ℝ (Set.range x)
  let : FiniteDimensional ℝ F₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let z := F₀.starProjection y
  let b := (sourceGaussianCovarianceBlock P X X)⁻¹.mulVec ((sourceGaussianCovarianceBlock P X Y).col j)
  let πj := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ)
  let A : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ := ∑ i, b i • EuclideanSpace.proj i
  let D := fun ω => πj (Y ω) - A (X ω)
  have hA (u) : A u = ∑ i, b i * u i := by
    simp only [A, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    rfl
  have hchange : (fun ω => Y ω j - ∑ i, b i * X ω i) = D :=
    funext fun ω => by rw [← hA]; rfl
  dsimp only
  rw [hchange]
  obtain ⟨_,hce,hproj,hrep,_,_,_,_⟩ :=
    source_gaussian_regression_coordinate_projection P X Y hmX hg hmx hinv j
  have hz : ⇑z =ᵐ[P] fun ω => A (X ω) := by
    change ⇑(F₀.starProjection y) =ᵐ[P] _
    rw [hproj]
    simpa only [hA] using hrep
  let prX := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))
  let prY := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))
  let T := (πj.comp prY - A.comp prX).prod prX
  have hjoint : HasGaussianLaw (fun ω => (D ω,X ω)) P := hg.map T
  have hDmean : (∫ ω, D ω ∂P) = 0 := by
    dsimp only [D]
    rw [integral_sub (πj.integrable_comp hg.snd.integrable) (A.integrable_comp hg.fst.integrable),
      πj.integral_comp_comm hg.snd.integrable, A.integral_comp_comm hg.fst.integrable, hmy, hmx]
    simp
  have hDrep : D =ᵐ[P] fun ω => Y ω j - z ω := hz.mono fun ω h => congrArg (Y ω j - ·) h.symm
  have hDlp := hjoint.fst.memLp_two
  have hyrep : ⇑y =ᵐ[P] fun ω => Y ω j := MemLp.coeFn_toLp _
  have hclass : hDlp.toLp D = y-z := by
    apply Lp.ext
    filter_upwards [hDlp.coeFn_toLp, hDrep, Lp.coeFn_sub y z,hyrep] with ω hw hr hs hy
    exact hw.trans (hr.trans ((congrArg (· - z ω) hy.symm).trans hs.symm))
  have horth (i : Fin p) : inner ℝ (y-z) (x i) = 0 :=
    F₀.starProjection_inner_eq_zero y (x i) (Submodule.subset_span ⟨i,rfl⟩)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p => ℝ)
  let pack : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)
  have hpack : HasGaussianLaw (fun ω => (fun _ : Fin 1 => D ω, (X ω).ofLp)) P :=
    hjoint.map (pack.prodMap e.toContinuousLinearMap)
  have hi : IndepFun D X P := by
    have h := (gaussian_pair_indep_iff_coordinate_covariance_zero _ _ hpack).mpr
      (fun _ i => ?_)
    · exact h.comp (measurable_pi_apply (0 : Fin 1)) e.symm.continuous.measurable
    · have hxi : MemLp (fun ω => X ω i) 2 P := hg.fst.memLp_two.continuousLinearMap_comp
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ)
      change covariance D (fun ω => X ω i) P = 0
      rw [covariance_eq_sub hDlp hxi, hDmean, zero_mul, sub_zero]
      calc
        _ = inner ℝ (hDlp.toLp D) (x i) := (real_L2_inner_toLp_eq_integral_product _ _ hDlp hxi).symm
        _ = 0 := hclass ▸ horth i
  have hmD : Measurable D := (πj.measurable.comp hmY).sub (A.measurable.comp hmX)
  have hdce := independent_centered_condExp_eq_zero hmD.comap_le hmX.comap_le D
    (comap_measurable D).stronglyMeasurable ((IndepFun_iff_Indep D X P).mp hi)
    hjoint.fst.integrable hDmean
  have hp : StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun ω => A (X ω)) :=
    (A.measurable.comp (comap_measurable X)).stronglyMeasurable
  have hpred := condExp_of_stronglyMeasurable (μ := P) hmX.comap_le hp (A.integrable_comp hg.fst.integrable)
  have hyce : P[fun ω => Y ω j | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω => A (X ω) := by
    have hsub := condExp_sub (πj.integrable_comp hg.snd.integrable) (A.integrable_comp hg.fst.integrable)
      (MeasurableSpace.comap X inferInstance)
    filter_upwards [hsub,hdce] with ω hs hd
    change P[D | MeasurableSpace.comap X inferInstance] ω =
      P[fun ω => πj (Y ω) | MeasurableSpace.comap X inferInstance] ω -
      P[fun ω => A (X ω) | MeasurableSpace.comap X inferInstance] ω at hs
    rw [hpred, hd] at hs
    exact sub_eq_zero.mp hs.symm
  have hfull : (condExpL2 ℝ ℝ hmX.comap_le y : Lp ℝ 2 P) = z :=
    Lp.ext (hce.trans (hyce.trans hz.symm))
  refine ⟨hDrep, ?_, hDmean, horth, hi, hdce, hfull, ?_, ?_⟩
  · exact hjoint.congr <| Filter.Eventually.of_forall fun ω =>
      Prod.ext (congrFun hchange.symm ω) rfl
  · simpa only [hA] using hyce
  · intro v hv
    let : Fact (MeasurableSpace.comap X inferInstance ≤ ‹MeasurableSpace Ω›) := ⟨hmX.comap_le⟩
    let F := lpMeas ℝ ℝ (MeasurableSpace.comap X inferInstance) 2 P
    have hF : F.starProjection y = z := hfull
    change inner ℝ (y-z) v = 0
    rw [← hF]
    exact F.starProjection_inner_eq_zero y v hv

end ProSto.Gaussian
