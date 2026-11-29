import ProSto.Gaussian.SourceSingularRegressionResidual
import ProSto.Gaussian.SourceGaussianCovarianceImageSupport

/-! French lines 735–736 and 742. Conditioning a jointly Gaussian pair with
possibly singular predictor covariance, including the choice of kernel version. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ProbabilityTheory InnerProductSpace

namespace ProSto.Gaussian

/-- The spectral reciprocal is inverse to K on its range and zero on the
orthogonal complement, which is the kernel of K. -/
theorem covariancePseudoinverse_on_range_and_orthogonal {p : ℕ} (K : Matrix (Fin p) (Fin p) ℝ)
    (hs : K.IsHermitian) :
    let k := K.toEuclideanLin
    let g := (covariancePseudoinverse K).toEuclideanLin
    k.rangeᗮ = k.ker ∧
      (∀ v ∈ k.range, g v ∈ k.range ∧ k (g v) = v ∧ g (k v) = v) ∧
      ∀ v ∈ k.rangeᗮ, g v = 0 := by
  let G := covariancePseudoinverse K
  obtain ⟨_, hc, hkgk, _, hz⟩ := covariancePseudoinverse_properties K hs
  have hOrth := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hs).orthogonal_range
  refine ⟨hOrth, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    have hcomm (v : EuclideanSpace ℝ (Fin p)) :
        G.toEuclideanLin (K.toEuclideanLin v) = K.toEuclideanLin (G.toEuclideanLin v) := by
      apply WithLp.ofLp_injective
      change G.mulVec (K.mulVec v.ofLp) = K.mulVec (G.mulVec v.ofLp)
      rw [mulVec_mulVec, mulVec_mulVec, hc]
    have hfix : K.toEuclideanLin (G.toEuclideanLin (K.toEuclideanLin w)) = K.toEuclideanLin w := by
      apply WithLp.ofLp_injective
      change K.mulVec (G.mulVec (K.mulVec w.ofLp)) = K.mulVec w.ofLp
      rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc K G K, hkgk]
    exact ⟨⟨G.toEuclideanLin w, (hcomm w).symm⟩, hfix, (hcomm _).trans hfix⟩
  · intro v hv
    rw [hOrth] at hv
    apply WithLp.ofLp_injective
    exact hz v.ofLp (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hv))

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (hmX : Measurable X) (hmY : Measurable Y) (hg : HasGaussianLaw (fun ω => (X ω, Y ω)) P)

include hmX hmY hg

/-- The conditional law, affine Gaussian conditional expectation and independent
Gaussian residual with K⁺, on the original space and without rank assumptions. -/
theorem source_singular_gaussian_conditional_law :
    let K := sourceGaussianCovarianceBlock P X X
    let C := sourceGaussianCovarianceBlock P X Y
    let L := sourceGaussianCovarianceBlock P Y Y
    let G := covariancePseudoinverse K
    let S := L - C.transpose * G * C
    let pred := fun x => (∫ z, Y z ∂P) + regressionCoefficient C G (x - ∫ z, X z ∂P)
    let ce := P[Y | MeasurableSpace.comap X inferInstance]
    let ε := fun ω => Y ω - ce ω
    S.PosSemidef ∧
      (∀ᵐ x ∂P.map X, condDistrib Y X P x = multivariateGaussian (pred x) S ∧
        gaussianCovarianceMatrix (condDistrib Y X P x) = S) ∧
      (ce =ᵐ[P] fun ω => pred (X ω)) ∧ HasGaussianLaw ce P ∧
      HasLaw ε (multivariateGaussian 0 S) P ∧ IndepFun ε X P ∧
      (∀ ω, Y ω = ce ω + ε ω) := by
  let K := sourceGaussianCovarianceBlock P X X
  let C := sourceGaussianCovarianceBlock P X Y
  let L := sourceGaussianCovarianceBlock P Y Y
  let G := covariancePseudoinverse K
  let A := regressionCoefficient C G
  let S := L - C.transpose * G * C
  let mx := ∫ z, X z ∂P
  let my := ∫ z, Y z ∂P
  let pred := fun x => my + A (x - mx)
  let R := fun ω => Y ω - my - A (X ω - mx)
  let ce := P[Y | MeasurableSpace.comap X inferInstance]
  obtain ⟨hS, hR, _, _, hi⟩ := source_singular_gaussian_regression_residual P X Y hmX hmY hg
  have hmR : Measurable R := by dsimp [R]; fun_prop
  have hp : Measurable pred := by dsimp [pred]; fun_prop
  have hk := condDistrib_eq_shiftKernel_of_independent_residual X R Y hmX hmR hmY pred hp
    hi.symm (by intro ω; dsimp [pred,R]; abel)
  have hgauss : ∀ᵐ x ∂P.map X, condDistrib Y X P x = multivariateGaussian (pred x) S := by
    filter_upwards [hk] with x hx
    rw [hx, regressionShiftKernel_apply, hR.map_eq, regression_map_add_multivariateGaussian]
  have hce : ce =ᵐ[P] fun ω => pred (X ω) := by
    filter_upwards [condExp_ae_eq_integral_condDistrib' hmX hg.snd.integrable,
      ae_of_ae_map hmX.aemeasurable hgauss] with ω he hker
    exact he.trans (by rw [hker,integral_id_multivariateGaussian])
  have hceG : HasGaussianLaw ce P := by
    apply (affine_image_hasGaussianLaw hg.fst A (my - A mx)).congr
    filter_upwards [hce] with ω he
    rw [he]
    dsimp [pred]; rw [map_sub]; abel
  have her : R =ᵐ[P] fun ω => Y ω - ce ω := by
    filter_upwards [hce] with ω he
    rw [he]; dsimp [R,pred]; abel
  refine ⟨hS, ?_, hce, hceG, hR.congr her.symm, hi.congr her .rfl, fun ω => by dsimp; abel⟩
  filter_upwards [hgauss] with x hx
  refine ⟨hx, ?_⟩
  rw [hx]
  ext i j
  rw [gaussianCovarianceMatrix_entry, covariance_eval_multivariateGaussian hS]

/-- The formula gives a Markov conditional-law version at every point of
the affine support. Any chosen Markov kernel can be prescribed on its complement. -/
theorem source_singular_gaussian_conditional_version
    (outside : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))) [IsMarkovKernel outside] :
    let K := sourceGaussianCovarianceBlock P X X
    let C := sourceGaussianCovarianceBlock P X Y
    let G := covariancePseudoinverse K
    let S := sourceGaussianCovarianceBlock P Y Y - C.transpose * G * C
    let pred := fun x => (∫ z, Y z ∂P) + regressionCoefficient C G (x - ∫ z, X z ∂P)
    let carrier := {x | x - (∫ z, X z ∂P) ∈ LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) K).toLinearMap}
    (P.map X).support = carrier ∧
      ∃ κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q)),
        IsMarkovKernel κ ∧ κ =ᵐ[P.map X] condDistrib Y X P ∧
        (P.map X) ⊗ₘ κ = P.map (fun ω => (X ω, Y ω)) ∧
        (∀ x ∈ carrier, κ x = multivariateGaussian (pred x) S) ∧
        ∀ x ∉ carrier, κ x = outside x := by
  classical
  let ν := P.map X
  let K := sourceGaussianCovarianceBlock P X X
  let C := sourceGaussianCovarianceBlock P X Y
  let G := covariancePseudoinverse K
  let S := sourceGaussianCovarianceBlock P Y Y - C.transpose * G * C
  let pred := fun x => (∫ z, Y z ∂P) + regressionCoefficient C G (x - ∫ z, X z ∂P)
  have hsupp := source_gaussian_covariance_image_support P X hmX hg.fst
  have hp : Measurable pred := by dsimp [pred]; fun_prop
  let γ := regressionShiftKernel pred hp (multivariateGaussian 0 S)
  have : IsMarkovKernel γ := by
    unfold γ regressionShiftKernel
    exact Kernel.IsMarkovKernel.map _ (by fun_prop)
  let κ := Kernel.piecewise (s := ν.support) Measure.isClosed_support.measurableSet γ outside
  have hγ (x) : γ x = multivariateGaussian (pred x) S := by
    exact (regressionShiftKernel_apply pred hp (multivariateGaussian 0 S) x).trans
      (regression_map_add_multivariateGaussian (pred x) S)
  have hk : κ =ᵐ[ν] condDistrib Y X P := by
    filter_upwards [ν.support_mem_ae, (source_singular_gaussian_conditional_law P X Y hmX hmY hg).2.1]
      with x hx hcond
    calc
      κ x = γ x := by simp [κ, Kernel.piecewise_apply, hx]
      _ = _ := (hγ x).trans hcond.1.symm
  refine ⟨hsupp, κ, inferInstance, hk, ?_, ?_, ?_⟩
  · exact (Measure.compProd_congr hk).trans (compProd_map_condDistrib hmX.aemeasurable hmY.aemeasurable)
  · intro x hx
    have hx' : x ∈ ν.support := hsupp.symm ▸ hx
    calc
      κ x = γ x := by simp [κ, Kernel.piecewise_apply, hx']
      _ = _ := hγ x
  · intro x hx
    have hx' : x ∉ ν.support := fun h => hx (hsupp ▸ h)
    simp [κ, Kernel.piecewise_apply, hx']

end ProSto.Gaussian
