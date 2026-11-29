import ProSto.Gaussian.SourceConditionalGaussianSchurLaw
import ProSto.Gaussian.VgcovSourceIndependence
import ProSto.Gaussian.MaxwellSmoothingCovariance
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! The independent response-noise reduction at French lines 777–780. -/

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Topology ProbabilityTheory

namespace ProSto.Gaussian

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Perturb only the second member of a joint law using independent N(0,I) noise. -/
noncomputable def regressionNoiseLaw {p q : ℕ} (μ : Measure (E p × E q)) (r : ℝ) :
    Measure (E p × E q) :=
  (μ.prod (multivariateGaussian (0 : E q) 1)).map (fun u => (u.1.1,u.1.2 + r • u.2))

/-- Every pair can be lifted to an independent standard-normal extension while
preserving its full joint distribution. -/
theorem source_regression_noise_coupling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ} (X : Ω → E p) (Y : Ω → E q)
    (hmX : Measurable X) (hmY : Measurable Y) :
    let N := multivariateGaussian (0 : E q) 1
    let Q := P.prod N
    let V := fun u : Ω × E q => (X u.1,Y u.1)
    HasLaw V (P.map (fun ω => (X ω,Y ω))) Q ∧ HasLaw Prod.snd N Q ∧
      IndepFun V Prod.snd Q ∧ ∀ r : ℝ, Q.map (fun u : Ω × E q => (X u.1,Y u.1 + r • u.2)) =
        regressionNoiseLaw (P.map (fun ω => (X ω,Y ω))) r := by
  dsimp only
  refine ⟨⟨((hmX.prodMk hmY).comp measurable_fst).aemeasurable,?_⟩,
    ⟨measurable_snd.aemeasurable,by simp⟩,indepFun_prod (hmX.prodMk hmY) measurable_id,?_⟩
  · rw [show (fun u : Ω × E q => (X u.1,Y u.1)) = (fun ω => (X ω,Y ω)) ∘ Prod.fst from rfl,
    ← Measure.map_map (hmX.prodMk hmY) measurable_fst]
    simp
  · intro r
    let N := multivariateGaussian (0 : E q) 1
    let V := fun ω => (X ω,Y ω)
    have hmap : (P.map V).prod N = (P.prod N).map (Prod.map V id) := by
      simpa only [Measure.map_id] using Measure.map_prod_map P N (hmX.prodMk hmY) measurable_id
    unfold regressionNoiseLaw
    rw [hmap,Measure.map_map (by fun_prop) ((hmX.prodMk hmY).prodMap measurable_id)]
    rfl

/-- Positive noise in the response alone gives an invertible joint covariance
when the predictor covariance is invertible, even for a singular original joint law. -/
theorem source_regression_noise_regularization {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ} (X : Ω → E p) (Y Z : Ω → E q)
    (hmX : Measurable X) (hmY : Measurable Y)
    (hg : HasGaussianLaw (fun ω => (X ω,Y ω)) P) (hZ : HasLaw Z (multivariateGaussian 0 1) P)
    (hind : IndepFun (fun ω => (X ω,Y ω)) Z P)
    (hinv : IsUnit (sourceGaussianCovarianceBlock P X X).det) (r : ℝ) (hr : 0 < r) :
    let K := sourceGaussianCovarianceBlock P X X
    let C := sourceGaussianCovarianceBlock P X Y
    let L := sourceGaussianCovarianceBlock P Y Y
    let Y' := fun ω => Y ω + r • Z ω
    HasGaussianLaw (fun ω => (X ω,Y' ω)) P ∧ sourceGaussianCovarianceBlock P X Y' = C ∧
      sourceGaussianCovarianceBlock P Y' Y' = L+r^2 • (1 : Matrix (Fin q) (Fin q) ℝ) ∧
      IsUnit (fromBlocks K (sourceGaussianCovarianceBlock P X Y')
        (sourceGaussianCovarianceBlock P X Y').transpose (sourceGaussianCovarianceBlock P Y' Y')) := by
  let K := sourceGaussianCovarianceBlock P X X
  let C := sourceGaussianCovarianceBlock P X Y
  let L := sourceGaussianCovarianceBlock P Y Y
  let A := ContinuousLinearMap.fst ℝ (E p) (E q)
  let B := ContinuousLinearMap.snd ℝ (E p) (E q)
  let V := ContinuousLinearMap.fst ℝ (E p × E q) (E q)
  let W := ContinuousLinearMap.snd ℝ (E p × E q) (E q)
  have hg' := (hind.hasGaussianLaw hg hZ.hasGaussianLaw).map ((A.comp V).prod (B.comp V+r • W))
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin q => ℝ)
  have hlp {k} {f : Ω → E k} (h : HasGaussianLaw f P) (i : Fin k) :
      MemLp (fun ω => f ω i) 2 P := h.memLp_two.continuousLinearMap_comp
        (EuclideanSpace.proj i : E k →L[ℝ] ℝ)
  have hC : sourceGaussianCovarianceBlock P X (fun ω => Y ω + r • Z ω) = C := by
    ext i j
    have h := hind.comp (((EuclideanSpace.proj i : E p →L[ℝ] ℝ).measurable).comp measurable_fst)
      (EuclideanSpace.proj j : E q →L[ℝ] ℝ).measurable
    have h0 : covariance (fun ω => X ω i) (fun ω => Z ω j) P = 0 :=
      h.covariance_eq_zero (hlp hg.fst i) (hlp hZ.hasGaussianLaw j)
    change covariance (fun ω => X ω i) ((fun ω => Y ω j) + r • fun ω => Z ω j) P = _
    rw [covariance_add_right (hlp hg.fst i) (hlp hg.snd j) ((hlp hZ.hasGaussianLaw j).const_smul r),
      covariance_smul_right, h0, mul_zero,add_zero]
    rfl
  have hL : sourceGaussianCovarianceBlock P (fun ω => Y ω + r • Z ω) (fun ω => Y ω + r • Z ω) =
      L+r^2 • (1 : Matrix (Fin q) (Fin q) ℝ) := by
    apply maxwell_smoothing_covariance_eq_add_noise (μ := P) (fun ω => (Y ω).ofLp)
      (fun ω => (Z ω).ofLp) _ r (hlp hg.snd) (hlp hZ.hasGaussianLaw)
      (hind.comp (e.continuous.measurable.comp measurable_snd) e.continuous.measurable) _ (fun _ => rfl)
    ext i j
    exact canonicalGaussian_coordinate_covariance Z 0 1 Matrix.PosSemidef.one hZ i j
  refine ⟨hg',hC,hL,?_⟩
  rw [hC,hL]
  change IsUnit (fromBlocks K C C.transpose (L+r^2 • 1))
  let := (K.isUnit_iff_isUnit_det.mpr (show IsUnit K.det from hinv)).invertible
  apply Matrix.isUnit_fromBlocks_iff_of_invertible₁₁.mpr
  rw [Matrix.invOf_eq_nonsing_inv]
  let split := (EuclideanSpace.sumEquivProd :
    EuclideanSpace ℝ (Fin p ⊕ Fin q) ≃L[ℝ] E p × E q)
  let U := fun ω => split.symm (X ω,Y ω)
  have hmU : Measurable U := split.symm.continuous.measurable.comp (hmX.prodMk hmY)
  let : IsGaussian (P.map U) := (hg.map split.symm.toContinuousLinearMap).isGaussian_map
  have hblock : fromBlocks K C C.transpose L = gaussianCovarianceMatrix (P.map U) := by
    ext i j
    rw [gaussianCovarianceMatrix_entry, covariance_map (by fun_prop) (by fun_prop) hmU.aemeasurable]
    cases i <;> cases j
    · rfl
    · rfl
    · exact covariance_comm _ _
    · rfl
  have hS := regressionCanonical_schur_posSemidef K C L
    (hblock ▸ gaussianCovarianceMatrix_posSemidef _) hinv
  have hpos := Matrix.PosDef.posSemidef_add hS
    (Matrix.PosDef.one.smul (show 0 < r^2 from sq_pos_of_pos hr))
  change IsUnit ((L+r^2 • 1) - C.transpose * K⁻¹ * C)
  rw [show (L+r^2 • 1) - C.transpose * K⁻¹ * C = (L - C.transpose * K⁻¹ * C)+r^2 • 1 by abel]
  exact hpos.isUnit

/-- The regularized joint laws determine the original law by weak convergence
along any sequence of scales tending to zero. -/
theorem source_regression_noise_law_recovery {p q : ℕ} (μ ν : Measure (E p × E q))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0))
    (heq : ∀ n, regressionNoiseLaw μ (r n) = regressionNoiseLaw ν (r n)) : μ = ν := by
  let T := fun (n : ℕ) (u : (E p × E q) × E q) => (u.1.1,u.1.2 + r n • u.2)
  let N := multivariateGaussian (0 : E q) 1
  have conv (ρ : Measure (E p × E q)) [IsProbabilityMeasure ρ] :
      TendstoInDistribution T atTop Prod.fst (fun _ => ρ.prod N) (ρ.prod N) := by
    apply tendstoInDistribution_of_ae_tendsto (fun n => (by fun_prop : Measurable (T n)).aemeasurable)
      measurable_fst.aemeasurable
    apply ae_of_all
    intro u
    have ht := (tendsto_const_nhds (x := u.1.2)).add (hr.smul_const u.2)
    exact tendsto_const_nhds.prodMk_nhds (by simpa using ht)
  have h := (conv μ).tendsto
  have h' := (conv ν).tendsto
  have he : (fun n => (⟨(μ.prod N).map (T n),inferInstance⟩ : ProbabilityMeasure (E p × E q))) =
      (fun n => (⟨(ν.prod N).map (T n),inferInstance⟩ : ProbabilityMeasure (E p × E q))) :=
    funext fun n => Subtype.ext (heq n)
  rw [he] at h
  have hu : (⟨(μ.prod N).map Prod.fst,inferInstance⟩ : ProbabilityMeasure (E p × E q)) =
      ⟨(ν.prod N).map Prod.fst,inferInstance⟩ := tendsto_nhds_unique (X := ProbabilityMeasure (E p × E q)) h h'
  simpa [N] using congrArg (fun a : ProbabilityMeasure (E p × E q) => (a : Measure (E p × E q))) hu

/-- A conditional-kernel identity follows from its regularized joint-law
identities at positive scales, by uniqueness of disintegration. -/
theorem source_regression_noise_conditional_recovery {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ} (X : Ω → E p) (Y : Ω → E q)
    (hmX : Measurable X) (hmY : Measurable Y) (κ : Kernel (E p) (E q)) [IsMarkovKernel κ]
    (h : ∀ r : ℝ, 0 < r → regressionNoiseLaw (P.map (fun ω => (X ω,Y ω))) r =
      regressionNoiseLaw ((P.map X) ⊗ₘ κ) r) : condDistrib Y X P =ᵐ[P.map X] κ := by
  apply condDistrib_ae_eq_of_measure_eq_compProd hmX.aemeasurable hmY.aemeasurable
  apply source_regression_noise_law_recovery _ _ _ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact fun n => h _ (by positivity)

end ProSto.Gaussian
