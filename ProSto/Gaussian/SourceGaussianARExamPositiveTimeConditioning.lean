import ProSto.Gaussian.SourceGaussianARExamThreePointCorrection
import ProSto.Gaussian.SourceGaussianARConditionalIndependence

/-! The Gaussian autoregression exam conditions only on the *positive*
observation times other than the chosen pair. Eliminating time zero takes
a Schur complement of the full precision matrix. -/

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder
noncomputable section
namespace ProSto.Gaussian

private def splitTimeZero (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) Sum.inr
  left_inv := by
    rintro (i | i)
    · fin_cases i; rfl
    · rfl
  right_inv := Fin.cases rfl (fun _ => rfl)

/-- The positive-time marginal of the full covariance has tridiagonal
precision. Eliminating time zero can only change the first diagonal entry. -/
theorem gaussian_ar_exam_positive_precision_tridiagonal (θ : ℝ) (n : ℕ) :
    let T := gaussianARInnovationMatrix θ n
    let H := T.transpose * T
    let G := (H⁻¹).submatrix Fin.succ Fin.succ
    G.PosDef ∧ ∀ i j : Fin n, i.val+1 < j.val ∨ j.val+1 < i.val → G⁻¹ i j = 0 := by
  intro T H G
  have hdet : H.det = 1 := by simp [H,Matrix.det_mul,T,(gaussianARInnovationMatrix_triangular_det θ n).2]
  have hps : H.PosSemidef := by
    simpa only [H, Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self T
  have hH := hps.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (hdet ▸ isUnit_one))
  let e := splitTimeZero n
  let J := H.submatrix e e
  have hJ : J.PosDef := hH.submatrix e.injective
  have hblocks : Matrix.fromBlocks J.toBlocks₁₁ J.toBlocks₁₂ J.toBlocks₁₂.transpose J.toBlocks₂₂ = J := by
    rw [show J.toBlocks₁₂.transpose = J.toBlocks₂₁ by
      ext i j
      exact hJ.isHermitian.apply (.inr i) (.inl j), Matrix.fromBlocks_toBlocks]
  obtain ⟨_, hS, hblock, _⟩ := covariance_precision_block_data J.toBlocks₁₁ J.toBlocks₁₂
    J.toBlocks₂₂ (hblocks ▸ hJ.posSemidef) (hblocks ▸ hJ.isUnit)
  rw [hblocks] at hblock
  have hsub : J⁻¹.toBlocks₂₂ = G := by
    simp only [J, Matrix.inv_submatrix_equiv]
    rfl
  rw [hsub] at hblock
  have hprec := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A⁻¹) hblock
  rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS)] at hprec
  refine ⟨hH.inv.submatrix (Fin.succ_injective n), ?_⟩
  intro i j hgap
  have he0 (k : Fin n) (hk : 0 < k.val) : J.toBlocks₁₂ 0 k = 0 := by
    change H 0 k.succ = 0
    apply gaussianAR_gram_tridiagonal θ n
    exact Or.inl (by simpa using hk)
  have hij : J.toBlocks₂₂ i j = 0 := by
    change H i.succ j.succ = 0
    apply gaussianAR_gram_tridiagonal θ n
    simpa using hgap
  rw [hprec, Matrix.sub_apply, hij]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
  rcases hgap with h | h
  · rw [he0 j (by omega)]
    ring
  · rw [he0 i (by omega)]
    ring

/-- The full-prefix covariance and its tridiagonal inverse in the original
process. The full matrix here includes time zero. -/
theorem gaussian_ar_exam_full_precision_tridiagonal
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : ℝ) (ε : ℕ → Ω → ℝ) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) (n : ℕ) :
    let X := gaussianARFromInnovations θ ε
    let T := gaussianARInnovationMatrix θ n
    let Y := fun ω => WithLp.toLp 2 (fun i : Fin (n+1) => X i.val ω)
    let C := gaussianCovarianceMatrix (P.map Y)
    C = (T.transpose*T)⁻¹ ∧ C⁻¹ = T.transpose*T ∧
      ∀ i j : Fin (n+1), i.val+1 < j.val ∨ j.val+1 < i.val → C⁻¹ i j = 0 := by
  intro X T Y C
  obtain ⟨hLaw,hInv⟩ := gaussianAR_observation_law_and_precision P θ X ε hi hl
    Filter.EventuallyEq.rfl (fun _ => Filter.Eventually.of_forall fun _ => rfl) n
  have hps : (T.transpose*T).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self T
  refine ⟨?_,hInv,?_⟩
  · change gaussianCovarianceMatrix (P.map Y) = _
    rw [hLaw.map_eq]
    ext i j
    rw [gaussianCovarianceMatrix_entry,covariance_eval_multivariateGaussian hps.inv]
  · intro i j h
    change (gaussianCovarianceMatrix (P.map Y))⁻¹ i j = 0
    rw [hInv]
    exact gaussianAR_gram_tridiagonal θ n i j h

/-- A Gaussian coordinate selection on the original sample space. -/
private theorem selected_law
    {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {P : Measure Ω} (Y : Ω → EuclideanSpace ℝ I)
    {K : Matrix I I ℝ} (hK : K.PosSemidef) (hY : HasLaw Y (multivariateGaussian 0 K) P)
    (c : J → I) :
    HasLaw (fun ω => WithLp.toLp 2 (fun j => Y ω (c j)))
      (multivariateGaussian 0 (K.submatrix c c)) P := by
  let A : Matrix J I ℝ := fun j i => if c j = i then 1 else 0
  have hv (x : EuclideanSpace ℝ I) : matrixEuclideanMap A x = WithLp.toLp 2 (fun j => x (c j)) := by
    apply WithLp.ofLp_injective 2
    rw [matrixEuclideanMap_apply_ofLp]
    ext j
    simp [A, Matrix.mulVec, dotProduct, ite_mul]
  have hc : A * K * A.transpose = K.submatrix c c := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
    simp [A, mul_ite, ite_mul]
  have h := (gaussian_affine_image_law_mean_covariance Y 0 K hK hY 0 A).1
  simp only [zero_add, map_zero, hc] at h
  simpa only [hv] using h

/-- The conditioning vector enumerates exactly the times 1 through n,
omitting the two designated observations. Both orders are allowed. -/
theorem gaussian_ar_exam_positive_time_conditional_independence
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (θ : ℝ) (ε : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (ε k)) (hi : iIndepFun ε P)
    (hl : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P) {n : ℕ} (i j : Fin n)
    (hgap : i.val+1 < j.val ∨ j.val+1 < i.val) :
    let X := gaussianARFromInnovations θ ε
    let rest := (Fintype.equivFin {k : Fin n // k ≠ i ∧ k ≠ j}).symm
    let W := fun ω => WithLp.toLp 2 (fun k => X ((rest k).val.val+1) ω)
    let V := fun ω => WithLp.toLp 2 ![X (i.val+1) ω, X (j.val+1) ω]
    ∀ᵐ w ∂P.map W, IndepFun (fun y : EuclideanSpace ℝ (Fin 2) => y 0) (fun y => y 1)
      (condDistrib V W P w) := by
  classical
  intro X rest W V
  let R := {k : Fin n // k ≠ i ∧ k ≠ j}
  let order : Fin (Fintype.card R) ⊕ Fin 2 → Fin n :=
    Sum.elim (fun k => (rest k).val) ![i,j]
  have hij : i ≠ j := by intro h; subst j; rcases hgap with h | h <;> omega
  have inj : Function.Injective order := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (rest.injective (Subtype.ext hab))
    · fin_cases b
      · exact ((rest a).prop.1 hab).elim
      · exact ((rest a).prop.2 hab).elim
    · fin_cases a
      · exact ((rest b).prop.1 hab.symm).elim
      · exact ((rest b).prop.2 hab.symm).elim
    · fin_cases a <;> fin_cases b <;> simp_all [order]
  have surj : Function.Surjective order := by
    intro k
    by_cases hki : k = i
    · exact ⟨.inr 0, hki.symm⟩
    by_cases hkj : k = j
    · exact ⟨.inr 1, hkj.symm⟩
    let a : R := ⟨k,hki,hkj⟩
    exact ⟨.inl (rest.symm a), congrArg Subtype.val (rest.apply_symm_apply a)⟩
  let e := Equiv.ofBijective order ⟨inj,surj⟩
  let T := gaussianARInnovationMatrix θ n
  let H := T.transpose * T
  let G := (H⁻¹).submatrix Fin.succ Fin.succ
  let C := G.submatrix e e
  let Y := fun ω => WithLp.toLp 2 (fun t : Fin (n+1) => X t.val ω)
  let Z := fun ω => WithLp.toLp 2 (fun t => X ((e t).val+1) ω)
  obtain ⟨hG,ht⟩ := gaussian_ar_exam_positive_precision_tridiagonal θ n
  have hC : C.PosDef := hG.submatrix e.injective
  have hY := (gaussianAR_observation_law_and_precision P θ X ε hi hl Filter.EventuallyEq.rfl
    (fun _ => Filter.Eventually.of_forall fun _ => rfl) n).1
  have hps : H.PosSemidef := by
    simpa only [H, Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self T
  have hZ : HasLaw Z (multivariateGaussian 0 C) P := selected_law Y hps.inv hY (Fin.succ ∘ e)
  have hX (k : ℕ) : Measurable (X k) := by
    induction k with
    | zero => exact hm 0
    | succ k hk => exact (measurable_const.mul hk).add (hm _)
  have hmZ : Measurable Z := (MeasurableEquiv.toLp 2 _).measurable.comp
    (Measurable.of_eval (fun k => hX ((e k).val+1)))
  have hb : Matrix.fromBlocks C.toBlocks₁₁ C.toBlocks₁₂ C.toBlocks₁₂.transpose C.toBlocks₂₂ = C := by
    rw [show C.toBlocks₁₂.transpose = C.toBlocks₂₁ by
      ext a b
      exact hC.isHermitian.apply (.inr a) (.inl b), Matrix.fromBlocks_toBlocks]
  have hd := gaussian_conditional_independence_source Z hmZ 0 C.toBlocks₁₁ C.toBlocks₁₂ C.toBlocks₂₂
    (hb ▸ hC.posSemidef) (hb ▸ hC.isUnit) (hb ▸ hZ)
  have hdiag : C⁻¹.toBlocks₂₂.IsDiag := by
    intro a b hab
    simp only [C, Matrix.inv_submatrix_equiv]
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact ht i j hgap
    · exact ht j i hgap.symm
    · exact (hab rfl).elim
  have he := hd.mpr (by simpa only [hb] using hdiag)
  have hW : regressionSourceX Z = W := rfl
  have hV : regressionSourceY Z = V := by
    funext ω
    ext k
    fin_cases k <;> rfl
  rw [hW,hV] at he
  filter_upwards [he] with w hw
  exact hw.indepFun (by decide : (0 : Fin 2) ≠ 1)

end ProSto.Gaussian
