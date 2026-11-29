import ProSto.Gaussian.SourceGaussianARPrecision
import ProSto.Gaussian.ConditionalIndependenceSource
import ProSto.Gaussian.SourceGaussianAffineImageMoments

/-! Conditional independence of separated observations given every remaining
coordinate of the AR(1) prefix in `ch-gaussiennes.tex` lines 873–876. -/

open MeasureTheory ProbabilityTheory
open scoped Matrix MatrixOrder

noncomputable section
namespace ProSto.Gaussian

private theorem gaussian_reindexed_law
    {Ω I J : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {P : Measure Ω} (Y : Ω → EuclideanSpace ℝ I)
    {K : Matrix I I ℝ} (hK : K.PosSemidef) (hY : HasLaw Y (multivariateGaussian 0 K) P)
    (e : J ≃ I) :
    HasLaw (fun ω => WithLp.toLp 2 (fun j => Y ω (e j)))
      (multivariateGaussian 0 (K.submatrix e e)) P := by
  let A : Matrix J I ℝ := fun j i => if e j = i then 1 else 0
  have hv (x : EuclideanSpace ℝ I) : matrixEuclideanMap A x = WithLp.toLp 2 (fun j => x (e j)) := by
    apply WithLp.ofLp_injective 2
    rw [matrixEuclideanMap_apply_ofLp]
    ext j
    simp [A, Matrix.mulVec, dotProduct, ite_mul]
  have hc : A * K * A.transpose = K.submatrix e e := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
    simp [A, mul_ite, ite_mul]
  have h := (gaussian_affine_image_law_mean_covariance Y 0 K hK hY 0 A).1
  simp only [zero_add, map_zero, hc] at h
  simpa only [hv] using h

private theorem gaussianAR_pair_block_conditional
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n p : ℕ} (θ : ℝ) (X ε : ℕ → Ω → ℝ) (hXm : ∀ k, Measurable (X k))
    (hi : iIndepFun ε P) (hε : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P)
    (h0 : X 0 =ᵐ[P] ε 0) (hs : ∀ k, ∀ᵐ ω ∂P, X (k + 1) ω = θ * X k ω + ε (k + 1) ω)
    (e : (Fin p ⊕ Fin 2) ≃ Fin (n + 1))
    (hgap : (e (.inr 0)).val + 1 < (e (.inr 1)).val) :
    let Z := fun ω => WithLp.toLp 2 (fun k => X (e k).val ω)
    ∀ᵐ x ∂P.map (regressionSourceX Z),
      IndepFun (fun y : EuclideanSpace ℝ (Fin 2) => y 0) (fun y => y 1)
        (condDistrib (regressionSourceY Z) (regressionSourceX Z) P x) := by
  let T := gaussianARInnovationMatrix θ n
  let H := T.transpose * T
  let Y := fun ω => WithLp.toLp 2 (fun k : Fin (n + 1) => X k.val ω)
  let Z := fun ω => WithLp.toLp 2 (fun k => X (e k).val ω)
  let G := (H⁻¹).submatrix e e
  have hdet : H.det = 1 := by simp [H, Matrix.det_mul, T, (gaussianARInnovationMatrix_triangular_det θ n).2]
  have hpsd : H.PosSemidef := by
    simpa only [H, Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self T
  have hH : H.PosDef := hpsd.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (hdet ▸ isUnit_one))
  have hG : G.PosDef := hH.inv.submatrix e.injective
  have hY := (gaussianAR_observation_law_and_precision P θ X ε hi hε h0 hs n).1
  have hZ : HasLaw Z (multivariateGaussian 0 G) P :=
    gaussian_reindexed_law Y hH.inv.posSemidef hY e
  have heq : Matrix.fromBlocks G.toBlocks₁₁ G.toBlocks₁₂ G.toBlocks₁₂.transpose G.toBlocks₂₂ = G := by
    rw [show G.toBlocks₁₂.transpose = G.toBlocks₂₁ from by
      ext i j
      exact (hG.isHermitian.apply (.inr i) (.inl j)), Matrix.fromBlocks_toBlocks]
  have hm : Measurable Z := (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval (fun k => hXm (e k).val))
  have hd := gaussian_conditional_independence_source Z hm 0 G.toBlocks₁₁ G.toBlocks₁₂ G.toBlocks₂₂
    (heq ▸ hG.posSemidef) (heq ▸ hG.isUnit) (heq ▸ hZ)
  have hdiag : G⁻¹.toBlocks₂₂.IsDiag := by
    intro i j hij
    simp only [G, Matrix.inv_submatrix_equiv, Matrix.nonsing_inv_nonsing_inv _ (hdet ▸ isUnit_one)]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact gaussianAR_gram_tridiagonal θ n _ _ (Or.inl hgap)
    · exact gaussianAR_gram_tridiagonal θ n _ _ (Or.inr hgap)
    · exact (hij rfl).elim
  filter_upwards [hd.mpr (by simpa only [heq] using hdiag)] with x hx
  exact hx.indepFun (show (0 : Fin 2) ≠ 1 by decide)

/-- Given all other observations of the prefix, the coordinates at two
indices separated by more than one step are independent under the actual
conditional law. The conditioning vector enumerates the entire complement. -/
theorem gaussianAR_nonadjacent_conditional_independence
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (θ : ℝ) (X ε : ℕ → Ω → ℝ) (hXm : ∀ k, Measurable (X k))
    (hi : iIndepFun ε P) (hε : ∀ k, HasLaw (ε k) (gaussianReal 0 1) P)
    (h0 : X 0 =ᵐ[P] ε 0) (hs : ∀ k, ∀ᵐ ω ∂P, X (k + 1) ω = θ * X k ω + ε (k + 1) ω)
    (i j : Fin (n + 1)) (hgap : i.val + 1 < j.val) :
    let rest := (Fintype.equivFin {k : Fin (n + 1) // k ≠ i ∧ k ≠ j}).symm
    let W := fun ω => WithLp.toLp 2 (fun k => X (rest k).val.val ω)
    let V := fun ω => WithLp.toLp 2 ![X i.val ω, X j.val ω]
    ∀ᵐ w ∂P.map W, IndepFun (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (fun v => v 1)
      (condDistrib V W P w) := by
  classical
  let R := {k : Fin (n + 1) // k ≠ i ∧ k ≠ j}
  let rest := (Fintype.equivFin R).symm
  let order : Fin (Fintype.card R) ⊕ Fin 2 → Fin (n + 1) :=
    Sum.elim (fun k => (rest k).val) ![i, j]
  have hij : i ≠ j := by intro h; subst j; omega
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
    let a : R := ⟨k, hki, hkj⟩
    exact ⟨.inl (rest.symm a), congrArg Subtype.val (rest.apply_symm_apply a)⟩
  let e := Equiv.ofBijective order ⟨inj, surj⟩
  have hk := gaussianAR_pair_block_conditional P θ X ε hXm hi hε h0 hs e hgap
  let Z := fun ω => WithLp.toLp 2 (fun k => X (e k).val ω)
  have hW : regressionSourceX Z = fun ω => WithLp.toLp 2 (fun k => X (rest k).val.val ω) := rfl
  have hV : regressionSourceY Z = fun ω => WithLp.toLp 2 ![X i.val ω, X j.val ω] := by
    funext ω
    ext k
    fin_cases k <;> rfl
  change ∀ᵐ w ∂P.map (regressionSourceX Z), _ at hk
  rw [hW, hV] at hk
  exact hk

end ProSto.Gaussian
