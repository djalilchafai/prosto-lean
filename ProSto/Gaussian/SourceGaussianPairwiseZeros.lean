import ProSto.Gaussian.ConditionalIndependenceSource
import ProSto.Gaussian.SourceGaussianAffineImageMoments

/-! The two pairwise interpretations of matrix zeros at French lines 845–847.
For a precision entry, conditioning includes every other coordinate. -/
open MeasureTheory ProbabilityTheory Matrix
noncomputable section
namespace ProSto.Gaussian

/-- Each individual covariance entry detects marginal independence of the
corresponding two Gaussian coordinates, even for singular covariance. -/
theorem source_gaussian_pair_covariance_zero
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {P : Measure Ω}
    (X : Ω → EuclideanSpace ℝ I) (m : EuclideanSpace ℝ I) (K : Matrix I I ℝ)
    (hK : K.PosSemidef) (hX : HasLaw X (multivariateGaussian m K) P) (i j : I) :
    IndepFun (fun ω => X ω i) (fun ω => X ω j) P ↔ K i j = 0 := by
  let : IsProbabilityMeasure P := hX.hasGaussianLaw.isProbabilityMeasure
  let π (k : I) := (EuclideanSpace.proj k : EuclideanSpace ℝ I →L[ℝ] ℝ)
  have hp : HasGaussianLaw (fun ω => (X ω i, X ω j)) P := hX.hasGaussianLaw.map ((π i).prod (π j))
  rw [← canonicalGaussian_coordinate_covariance X m K hK hX i j]
  exact ⟨fun h => covariance_eq_zero_of_independent h hp.fst.memLp_two hp.snd.memLp_two,
    hp.indepFun_of_covariance_eq_zero⟩

private theorem symm_two_diag_iff_entry (S : Matrix (Fin 2) (Fin 2) ℝ) (hs : S.IsHermitian) :
    S.IsDiag ↔ S 0 1 = 0 := by
  refine ⟨fun h => h (by decide : (0 : Fin 2) ≠ 1),?_⟩
  intro h i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h
  · exact (hs.apply 0 1).trans h
  · exact (hij rfl).elim

/-- Reorder the two named coordinates into the response block, keeping every
remaining coordinate in the predictor. The precision entry is read in the
original ordering. -/
private theorem precision_pair_reordered
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {P : Measure Ω}
    (X : Ω → EuclideanSpace ℝ I) (hm : Measurable X)
    (m : EuclideanSpace ℝ I) (K : Matrix I I ℝ) (hK : K.PosDef)
    (hX : HasLaw X (multivariateGaussian m K) P) {r : ℕ} (e : (Fin r ⊕ Fin 2) ≃ I) :
    letI : IsProbabilityMeasure P := hX.hasGaussianLaw.isProbabilityMeasure
    let Z := fun ω => WithLp.toLp 2 (fun k => X ω (e k))
    (∀ᵐ x ∂P.map (regressionSourceX Z), IndepFun (fun y : EuclideanSpace ℝ (Fin 2) => y 0)
      (fun y => y 1) (condDistrib (regressionSourceY Z) (regressionSourceX Z) P x)) ↔
      K⁻¹ (e (.inr 0)) (e (.inr 1)) = 0 := by
  let : IsProbabilityMeasure P := hX.hasGaussianLaw.isProbabilityMeasure
  let Z := fun ω => WithLp.toLp 2 (fun k => X ω (e k))
  let G := K.submatrix e e
  let μ := WithLp.toLp 2 (fun k => m (e k))
  let A : Matrix (Fin r ⊕ Fin 2) I ℝ := fun k i => if e k = i then 1 else 0
  have hv (v : EuclideanSpace ℝ I) : matrixEuclideanMap A v = WithLp.toLp 2 (fun k => v (e k)) := by
    apply WithLp.ofLp_injective 2
    rw [matrixEuclideanMap_apply_ofLp]
    ext k
    simp [A,mulVec,dotProduct,ite_mul]
  have ha : A * K * A.transpose = G := by
    ext k l
    simp only [Matrix.mul_apply,transpose_apply,submatrix_apply,G]
    simp [A,mul_ite,ite_mul]
  have hZ : HasLaw Z (multivariateGaussian μ G) P := by
    simpa only [zero_add,ha,hv] using (gaussian_affine_image_law_mean_covariance X m K
      hK.posSemidef hX 0 A).1
  have hZm : Measurable Z := by
    change Measurable (fun ω => WithLp.toLp 2 (fun k => X ω (e k)))
    exact (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval (fun k => (by fun_prop : Measurable (fun ω => X ω (e k)))))
  have hG : G.PosDef := hK.submatrix e.injective
  let B := G.toBlocks₁₁
  let C := G.toBlocks₁₂
  let D := G.toBlocks₂₂
  let S := D - C.transpose * B⁻¹ * C
  have heq : fromBlocks B C C.transpose D = G := by
    rw [show C.transpose = G.toBlocks₂₁ from by
      ext i j
      exact hG.isHermitian.apply (.inr i) (.inl j)]
    exact fromBlocks_toBlocks G
  have hpos : (fromBlocks B C C.transpose D).PosSemidef := heq ▸ hG.posSemidef
  have hunit : IsUnit (fromBlocks B C C.transpose D) := heq ▸ hG.isUnit
  obtain ⟨hB,_,_,hd⟩ := covariance_precision_block_data B C D hpos hunit
  have hdet := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hS : S.PosSemidef := regressionCanonical_schur_posSemidef B C D hpos hdet
  have hker := regressionCanonical_condDistrib Z hZm μ B C D hpos hdet (heq ▸ hZ)
  have hpoint (v : EuclideanSpace ℝ (Fin 2)) :
      IndepFun (fun y : EuclideanSpace ℝ (Fin 2) => y 0) (fun y => y 1)
        (multivariateGaussian v S) ↔ S 0 1 = 0 :=
    source_gaussian_pair_covariance_zero id v S hS ⟨aemeasurable_id,Measure.map_id⟩ 0 1
  have hpair : (∀ᵐ x ∂P.map (regressionSourceX Z), IndepFun (fun y : EuclideanSpace ℝ (Fin 2) => y 0)
      (fun y => y 1) (condDistrib (regressionSourceY Z) (regressionSourceX Z) P x)) ↔ S 0 1 = 0 := by
    constructor
    · intro h
      obtain ⟨x,hx,hk⟩ := (h.and hker).exists
      rw [hk] at hx
      exact (hpoint _).mp hx
    · intro h
      filter_upwards [hker] with x hx
      rw [hx]
      exact (hpoint _).mpr h
  rw [heq] at hd
  have hsym : G⁻¹.toBlocks₂₂.IsHermitian := hG.inv.isHermitian.submatrix Sum.inr
  exact hpair.trans (((symm_two_diag_iff_entry S hS.isHermitian).symm.trans hd).trans
    ((symm_two_diag_iff_entry _ hsym).trans (by simp only [G,Matrix.inv_submatrix_equiv]; rfl)))

/-- Any two distinct coordinates of an arbitrary full-rank Gaussian vector
are independent given the entire complement exactly when their precision entry vanishes. -/
theorem source_gaussian_pair_precision_zero
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] {P : Measure Ω}
    (X : Ω → EuclideanSpace ℝ I) (hm : Measurable X) (m : EuclideanSpace ℝ I)
    (K : Matrix I I ℝ) (hK : K.PosSemidef) (hu : IsUnit K)
    (hX : HasLaw X (multivariateGaussian m K) P) (i j : I) (hij : i ≠ j) :
    letI : IsProbabilityMeasure P := hX.hasGaussianLaw.isProbabilityMeasure
    let rest := (Fintype.equivFin {k : I // k ≠ i ∧ k ≠ j}).symm
    let W := fun ω => WithLp.toLp 2 (fun k => X ω (rest k).val)
    let V := fun ω => WithLp.toLp 2 ![X ω i, X ω j]
    (∀ᵐ w ∂P.map W, IndepFun (fun v : EuclideanSpace ℝ (Fin 2) => v 0) (fun v => v 1)
      (condDistrib V W P w)) ↔ K⁻¹ i j = 0 := by
  classical
  let : IsProbabilityMeasure P := hX.hasGaussianLaw.isProbabilityMeasure
  let R := {k : I // k ≠ i ∧ k ≠ j}
  let rest := (Fintype.equivFin R).symm
  let order : Fin (Fintype.card R) ⊕ Fin 2 → I := Sum.elim (fun k => (rest k).val) ![i,j]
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
    · exact ⟨.inr 0,hki.symm⟩
    by_cases hkj : k = j
    · exact ⟨.inr 1,hkj.symm⟩
    let a : R := ⟨k,hki,hkj⟩
    exact ⟨.inl (rest.symm a),congrArg Subtype.val (rest.apply_symm_apply a)⟩
  let e := Equiv.ofBijective order ⟨inj,surj⟩
  let Z := fun ω => WithLp.toLp 2 (fun k => X ω (e k))
  have hW : regressionSourceX Z = fun ω => WithLp.toLp 2 (fun k => X ω (rest k).val) := rfl
  have hV : regressionSourceY Z = fun ω => WithLp.toLp 2 ![X ω i,X ω j] := by
    funext ω
    ext k
    fin_cases k <;> rfl
  have h := precision_pair_reordered X hm m K (hK.posDef_iff_isUnit.mpr hu) hX e
  change (∀ᵐ w ∂P.map (regressionSourceX Z), IndepFun _ _ (condDistrib (regressionSourceY Z) _ P w)) ↔ _ at h
  rw [hW,hV] at h
  exact h

end ProSto.Gaussian
