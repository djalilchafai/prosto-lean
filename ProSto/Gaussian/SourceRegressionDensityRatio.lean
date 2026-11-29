import ProSto.Gaussian.SourceRegressionBlockInverseDeterminant
import ProSto.Gaussian.SourceConditionalGaussianSchurLaw
import ProSto.Gaussian.GaussianDensityCanonical
import ProSto.Gaussian.GvecSourceGaussianLimit
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! French lines 780–817. The quotient of the joint and predictor densities
reduces, by the Schur identities, to the Gaussian density of the response. -/

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace
open scoped ProbabilityTheory ENNReal
noncomputable section
namespace ProSto.Gaussian

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Coordinate form of the normalized Lebesgue density in the source. -/
def regressionGaussianPDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  Real.exp (-(v ⬝ᵥ K⁻¹.mulVec v)/2) / Real.sqrt ((2*Real.pi)^Fintype.card ι * K.det)

private theorem schur_quadratic {p q : ℕ} (K : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin q) ℝ) (L : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : (fromBlocks K C C.transpose L).PosSemidef) (hu : IsUnit (fromBlocks K C C.transpose L))
    (x : Fin p → ℝ) (y : Fin q → ℝ) :
    let Γ := fromBlocks K C C.transpose L
    let S := L - C.transpose*K⁻¹*C
    let m := (C.transpose*K⁻¹).mulVec x
    let z := Sum.elim x y
    z ⬝ᵥ Γ⁻¹.mulVec z - x ⬝ᵥ K⁻¹.mulVec x = (y-m) ⬝ᵥ S⁻¹.mulVec (y-m) := by
  let A := C.transpose*K⁻¹
  let S := L - C.transpose*K⁻¹*C
  have hK : K.transpose = K := by
    ext i j
    exact hΓ.isHermitian.apply (.inl i) (.inl j)
  have ht : A.transpose = K⁻¹*C := by
    simp only [A,transpose_mul,transpose_nonsing_inv,hK,transpose_transpose]
  have hinv : (fromBlocks K C C.transpose L)⁻¹ =
      fromBlocks (K⁻¹ + A.transpose*S⁻¹*A) (-(A.transpose*S⁻¹)) (-(S⁻¹*A)) S⁻¹ := by
    rw [source_regression_full_block_inverse K C L hΓ hu,ht]
    simp only [A,S,Matrix.mul_assoc]
  have move (v : Fin q → ℝ) : x ⬝ᵥ A.transpose.mulVec v = A.mulVec x ⬝ᵥ v :=
    (dotProduct_transpose_mulVec A x v).trans (dotProduct_comm _ _)
  dsimp only
  rw [hinv,fromBlocks_mulVec,sumElim_dotProduct_sumElim]
  change x ⬝ᵥ ((K⁻¹ + A.transpose*S⁻¹*A).mulVec x + (-(A.transpose*S⁻¹)).mulVec y) +
    y ⬝ᵥ ((-(S⁻¹*A)).mulVec x + S⁻¹.mulVec y) - x ⬝ᵥ K⁻¹.mulVec x =
    (y-A.mulVec x) ⬝ᵥ S⁻¹.mulVec (y-A.mulVec x)
  simp only [add_mulVec,neg_mulVec,← mulVec_mulVec,mulVec_sub,dotProduct_add,dotProduct_neg,
    sub_dotProduct,dotProduct_sub,move]
  ring

/-- The raw density quotient, its determinant prefactor and exponent
difference, and its simplified Schur Gaussian value, all pointwise. -/
theorem source_regression_density_quotient {p q : ℕ} (K : Matrix (Fin p) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin q) ℝ) (L : Matrix (Fin q) (Fin q) ℝ)
    (hΓ : (fromBlocks K C C.transpose L).PosSemidef) (hu : IsUnit (fromBlocks K C C.transpose L))
    (x : Fin p → ℝ) (y : Fin q → ℝ) :
    let Γ := fromBlocks K C C.transpose L
    let S := L-C.transpose*K⁻¹*C
    let m := (C.transpose*K⁻¹).mulVec x
    let z := Sum.elim x y
    let ratio := Real.sqrt (K.det / ((2*Real.pi)^q * Γ.det)) *
      Real.exp (-(z ⬝ᵥ Γ⁻¹.mulVec z - x ⬝ᵥ K⁻¹.mulVec x)/2)
    0 < regressionGaussianPDF K x ∧ regressionGaussianPDF Γ z / regressionGaussianPDF K x = ratio ∧
      ratio = regressionGaussianPDF S (y-m) := by
  let Γ := fromBlocks K C C.transpose L
  let S := L-C.transpose*K⁻¹*C
  obtain ⟨huK,huS⟩ := (source_regression_schur_invertibility K C L hΓ).mp hu
  have detK : 0 < K.det := by
    have h := (hΓ.posDef_iff_isUnit.mpr hu).submatrix
      (show Function.Injective (Sum.inl : Fin p → Fin p ⊕ Fin q) from Sum.inl_injective)
    exact h.det_pos
  have detS : 0 < S.det :=
    ((regressionCanonical_schur_posSemidef K C L hΓ (K.isUnit_iff_isUnit_det.mp huK)).posDef_iff_isUnit.mpr huS).det_pos
  let a := 2*Real.pi
  have ha : 0 < a := by dsimp [a]; positivity
  have hdet : Γ.det = K.det * S.det := source_regression_block_determinant K C L huK
  have hden : Real.sqrt (a^(p+q)*Γ.det) = Real.sqrt (a^p*K.det) * Real.sqrt (a^q*S.det) := by
    rw [pow_add,hdet,show a^p*a^q*(K.det*S.det) = (a^p*K.det)*(a^q*S.det) by ring,
      Real.sqrt_mul (by positivity)]
  have hpref : Real.sqrt (K.det / (a^q*Γ.det)) = (Real.sqrt (a^q*S.det))⁻¹ := by
    rw [hdet,show K.det / (a^q*(K.det*S.det)) = (a^q*S.det)⁻¹ by
      field_simp [detK.ne',detS.ne',ha.ne'],Real.sqrt_inv]
  let z := Sum.elim x y
  let u := z ⬝ᵥ Γ⁻¹.mulVec z
  let v := x ⬝ᵥ K⁻¹.mulVec x
  dsimp only
  simp only [regressionGaussianPDF,Fintype.card_fin,Fintype.card_sum]
  change 0 < Real.exp (-v/2) / Real.sqrt (a^p*K.det) ∧
    Real.exp (-u/2)/Real.sqrt (a^(p+q)*Γ.det)/(Real.exp (-v/2)/Real.sqrt (a^p*K.det)) =
      Real.sqrt (K.det/(a^q*Γ.det))*Real.exp (-(u-v)/2) ∧ _
  refine ⟨by positivity,?_,?_⟩
  · rw [hden,hpref,show -(u-v)/2 = -u/2-(-v/2) by ring, Real.exp_sub]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0<a^p*K.det by positivity)),
      ne_of_gt (Real.sqrt_pos.mpr (show 0<a^q*S.det by positivity))]
  · rw [schur_quadratic K C L hΓ hu x y]
    change Real.sqrt (K.det/(a^q*Γ.det)) * _ = _ / Real.sqrt (a^q*S.det)
    rw [hpref]
    simp only [div_eq_mul_inv,mul_comm]

private theorem gaussian_density_fin {n : ℕ} (m : E n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hp : M.PosSemidef) (hu : IsUnit M) :
    multivariateGaussian m M = volume.withDensity (fun v : E n =>
      ENNReal.ofReal (regressionGaussianPDF M (v-m).ofLp)) := by
  rw [multivariateGaussian_source_density m M hp hu]
  congr 1
  funext v
  simp only [regressionGaussianPDF,Fintype.card_fin,EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.ofLp_toEuclideanCLM,star_trivial]

private theorem pdf_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℝ) (u : κ → ℝ) :
    regressionGaussianPDF (M.reindex e e) u = regressionGaussianPDF M (u ∘ e) := by
  simp only [regressionGaussianPDF,inv_reindex,det_reindex_self,← Fintype.card_congr e]
  rw [show (M⁻¹.reindex e e).mulVec u = (M⁻¹.mulVec (u ∘ e)) ∘ e.symm from
      submatrix_mulVec_equiv M⁻¹ u _ e.symm, dotProduct_comp_equiv_symm]

private theorem joint_density {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {p q : ℕ} (X : Ω → E p) (Y : Ω → E q) (hmX : Measurable X) (hmY : Measurable Y)
    (hg : HasGaussianLaw (fun ω => (X ω,Y ω)) P)
    (hx : (∫ ω, X ω ∂P) = 0) (hy : (∫ ω, Y ω ∂P) = 0) :
    let K := sourceGaussianCovarianceBlock P X X
    let C := sourceGaussianCovarianceBlock P X Y
    let L := sourceGaussianCovarianceBlock P Y Y
    let Γ := fromBlocks K C C.transpose L
    IsUnit Γ → Γ.PosSemidef ∧ P.map (fun ω => (X ω,Y ω)) =
      volume.withDensity (fun z : E p × E q => ENNReal.ofReal
        (regressionGaussianPDF Γ (Sum.elim z.1.ofLp z.2.ofLp))) := by
  let K := sourceGaussianCovarianceBlock P X X
  let C := sourceGaussianCovarianceBlock P X Y
  let L := sourceGaussianCovarianceBlock P Y Y
  let Γ := fromBlocks K C C.transpose L
  change IsUnit Γ → Γ.PosSemidef ∧ _
  intro hu
  let e : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
  let T := (EuclideanSpace.finAddEquivProd : E (p+q) ≃L[ℝ] E p × E q)
  let W := fun ω => T.symm (X ω,Y ω)
  have hwm : Measurable W := T.symm.continuous.measurable.comp (hmX.prodMk hmY)
  have hw := hg.map T.symm.toContinuousLinearMap
  have h0 : sourceGvecMean P W = 0 := by
    change (∫ ω, T.symm.toContinuousLinearMap (X ω,Y ω) ∂P) = 0
    rw [T.symm.toContinuousLinearMap.integral_comp_comm hg.integrable,integral_pair hg.fst.integrable hg.snd.integrable,
      hx,hy,show ((0 : E p),(0 : E q)) = 0 from rfl,map_zero]
  have hentry (i j : Fin p ⊕ Fin q) : sourceGvecCov P W (e i) (e j) = Γ i j := by
    have hval (ω k) : W ω (e k) = Sum.elim (X ω).ofLp (Y ω).ofLp k := by
      have h : T (W ω) = (X ω,Y ω) := T.apply_symm_apply _
      cases k with
      | inl i => exact congrArg (fun u : E p × E q => u.1 i) h
      | inr j => exact congrArg (fun u : E p × E q => u.2 j) h
    simp only [sourceGvecCov,hval]
    cases i <;> cases j
    · rfl
    · rfl
    · exact covariance_comm _ _
    · rfl
  have hcov : sourceGvecCov P W = Γ.reindex e e := by
    ext i j
    simpa only [e.apply_symm_apply,Matrix.reindex_apply,Matrix.submatrix_apply] using hentry (e.symm i) (e.symm j)
  obtain ⟨hp,hwlaw⟩ := gvec_gaussian_actual_law W hwm hw
  rw [h0,hcov] at hp hwlaw
  have hΓ : Γ.PosSemidef := by
    have h := hp.1.submatrix e
    convert h using 1
    ext i j
    simp [Matrix.reindex_apply]
  refine ⟨hΓ,?_⟩
  have hu' : IsUnit (Γ.reindex e e) :=
    (isUnit_iff_isUnit_det _).mpr (by rw [det_reindex_self]; exact (isUnit_iff_isUnit_det _).mp hu)
  have hv : MeasurePreserving T volume volume :=
    (WithLp.volume_preserving_ofLp (E p) (E q)).comp
      ((PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin p ⊕ Fin q => ℝ)).measurePreserving.comp
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm).measurePreserving)
  have hpfn (w : E (p+q)) : regressionGaussianPDF (Γ.reindex e e) w.ofLp =
      regressionGaussianPDF Γ (Sum.elim (T w).1.ofLp (T w).2.ofLp) := by
    rw [pdf_reindex]
    congr 1
    funext k
    cases k <;> rfl
  have hpair : (fun ω => (X ω,Y ω)) = T ∘ W := funext fun ω => (T.apply_symm_apply _).symm
  rw [hpair,← Measure.map_map T.continuous.measurable hwm,hwlaw,
    gaussian_density_fin 0 _ hp.1 hu']
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply T.continuous.measurable hs,withDensity_apply _ (T.continuous.measurable hs),
    withDensity_apply _ hs]
  simp only [sub_zero,hpfn]
  exact hv.setLIntegral_comp_preimage_emb T.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun z : E p × E q => ENNReal.ofReal (regressionGaussianPDF Γ (Sum.elim z.1.ofLp z.2.ofLp))) s

/-- For the original centered jointly Gaussian observations, the displayed
joint and marginal Lebesgue densities give the actual conditional law by
division. The row is the Schur Gaussian density and its mean is the
conditional expectation. -/
theorem source_regression_conditional_density_calculation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (X : Ω → E p) (Y : Ω → E q) (hmX : Measurable X) (hmY : Measurable Y)
    (hg : HasGaussianLaw (fun ω => (X ω,Y ω)) P)
    (hx : (∫ ω, X ω ∂P) = 0) (hy : (∫ ω, Y ω ∂P) = 0) :
    let K := sourceGaussianCovarianceBlock P X X
    let C := sourceGaussianCovarianceBlock P X Y
    let L := sourceGaussianCovarianceBlock P Y Y
    let Γ := fromBlocks K C C.transpose L
    let S := L-C.transpose*K⁻¹*C
    let m := regressionCoefficient C K⁻¹
    let f := fun z : E p × E q => regressionGaussianPDF Γ (Sum.elim z.1.ofLp z.2.ofLp)
    let g := fun x : E p => regressionGaussianPDF K x.ofLp
    IsUnit Γ → P.map (fun ω => (X ω,Y ω)) = volume.withDensity (fun z => ENNReal.ofReal (f z)) ∧
      P.map X = volume.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      (∀ x y, 0 < g x ∧ f (x,y) / g x = regressionGaussianPDF S (y-m x).ofLp) ∧
      (∀ᵐ x ∂P.map X, condDistrib Y X P x =
        volume.withDensity (fun y => ENNReal.ofReal (f (x,y)/g x)) ∧
        condDistrib Y X P x = multivariateGaussian (m x) S ∧
        (∫ y, y ∂condDistrib Y X P x) = m x) ∧
      P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P] fun ω => m (X ω) := by
  let K := sourceGaussianCovarianceBlock P X X
  let C := sourceGaussianCovarianceBlock P X Y
  let L := sourceGaussianCovarianceBlock P Y Y
  let Γ := fromBlocks K C C.transpose L
  let S := L-C.transpose*K⁻¹*C
  let m := regressionCoefficient C K⁻¹
  let f := fun z : E p × E q => regressionGaussianPDF Γ (Sum.elim z.1.ofLp z.2.ofLp)
  let g := fun x : E p => regressionGaussianPDF K x.ofLp
  change IsUnit Γ → _
  intro hu
  obtain ⟨hΓ,hjoint⟩ := joint_density P X Y hmX hmY hg hx hy hu
  obtain ⟨huK,huS⟩ := (source_regression_schur_invertibility K C L hΓ).mp hu
  have hpK : K.PosSemidef := hΓ.submatrix Sum.inl
  have hpS := regressionCanonical_schur_posSemidef K C L hΓ (K.isUnit_iff_isUnit_det.mp huK)
  have hXlaw : P.map X = multivariateGaussian 0 K := by
    rw [(gvec_gaussian_actual_law X hmX hg.fst).2]
    congr 1
  have hmarg : P.map X = volume.withDensity (fun x => ENNReal.ofReal (g x)) := by
    simpa only [sub_zero] using hXlaw.trans (gaussian_density_fin 0 K hpK huK)
  have hquot (x : E p) (y : E q) : 0 < g x ∧ f (x,y)/g x = regressionGaussianPDF S (y-m x).ofLp := by
    obtain ⟨h1,h2,h3⟩ := source_regression_density_quotient K C L hΓ hu x.ofLp y.ofLp
    exact ⟨h1,h2.trans h3⟩
  let row := fun (x : E p) (y : E q) => ENNReal.ofReal (regressionGaussianPDF S (y-m x).ofLp)
  have hrow : Measurable (Function.uncurry row) := by
    dsimp only [row,regressionGaussianPDF,Function.uncurry,Matrix.mulVec,dotProduct]
    fun_prop
  have hgm : Measurable (fun x => ENNReal.ofReal (g x)) := by
    dsimp only [g,regressionGaussianPDF,Matrix.mulVec,dotProduct]
    fun_prop
  let κ := (Kernel.const (E p) (volume : Measure (E q))).withDensity row
  have hκ (x : E p) : κ x = multivariateGaussian (m x) S := by
    rw [show κ x = volume.withDensity (row x) by
      dsimp only [κ]
      rw [Kernel.withDensity_apply _ hrow,Kernel.const_apply]]
    exact (gaussian_density_fin (m x) S hpS huS).symm
  let : IsMarkovKernel κ := ⟨fun x => hκ x ▸ inferInstance⟩
  have hfac (z : E p × E q) : ENNReal.ofReal (g z.1) * row z.1 z.2 = ENNReal.ofReal (f z) := by
    obtain ⟨hpos,hh⟩ := hquot z.1 z.2
    change ENNReal.ofReal (g z.1) * ENNReal.ofReal _ = _
    rw [← hh,← ENNReal.ofReal_mul hpos.le]
    congr 1
    field_simp [hpos.ne']
  have hdis : P.map (fun ω => (X ω,Y ω)) = (P.map X) ⊗ₘ κ := by
    rw [hmarg,show κ = (Kernel.const (E p) (volume : Measure (E q))).withDensity row from rfl,
      Measure.withDensity_compProd_withDensity hgm hrow,Measure.compProd_const]
    simp only [hfac]
    exact hjoint
  have hid := condDistrib_ae_eq_of_measure_eq_compProd hmX.aemeasurable hmY.aemeasurable hdis
  have hker : ∀ᵐ x ∂P.map X, condDistrib Y X P x = multivariateGaussian (m x) S :=
    hid.mono fun x h => h.trans (hκ x)
  refine ⟨hjoint,hmarg,hquot,?_,?_⟩
  · filter_upwards [hker] with x he
    refine ⟨?_,he,he ▸ integral_id_multivariateGaussian⟩
    rw [he,gaussian_density_fin (m x) S hpS huS]
    congr 1
    funext y
    rw [(hquot x y).2]
  · filter_upwards [condExp_ae_eq_integral_condDistrib' hmX hg.snd.integrable,
      ae_of_ae_map hmX.aemeasurable hker] with ω h hr
    exact h.trans (by rw [hr,integral_id_multivariateGaussian])

end ProSto.Gaussian
