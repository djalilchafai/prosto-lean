import ProSto.Gaussian.CochranTheoremAssembly
import ProSto.Gaussian.CochranSubspaceProjectionBridge
import ProSto.Gaussian.AffineCanonicalLaw

/-! All Cochran conclusions on an arbitrary source probability space,
ch-gaussiennes.tex:329–342, with actual canonical projected Gaussian laws. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal MatrixOrder

namespace ProSto.Gaussian

theorem matrixEuclideanMap_eq_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : matrixEuclideanMap A = Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
  apply ContinuousLinearMap.ext
  intro x
  apply WithLp.ofLp_injective 2
  simp only [matrixEuclideanMap_apply_ofLp, Matrix.ofLp_toEuclideanCLM]

theorem orthogonal_projection_matrix_identities
    {n : Type*} [Fintype n] [DecidableEq n]
    (P : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n)
    (hself : P.adjoint = P) (hidem : P.comp P = P) :
    let A := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm P
    A.transpose = A ∧ A * A = A := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := n)
  refine ⟨?_, ?_⟩
  · have h := congrArg e.symm hself
    have hs : e.symm (star P) = star (e.symm P) := e.symm.map_star' P
    rw [ContinuousLinearMap.star_eq_adjoint] at hs
    rw [hs] at h
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, e] using h
  · have h := congrArg e.symm hidem
    change e.symm (P * P) = e.symm P at h
    rwa [map_mul] at h

/-- The source theorem from actual law, orthogonal subspaces and completeness;
rank identities, projection properties and canonical covariance are derived. -/
theorem cochran_full_source_theorem
    {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] {n : ℕ}
    (Psrc : Measure Ω) [IsProbabilityMeasure Psrc]
    (Z : Ω → EuclideanSpace ℝ (Fin n)) (hZ : Measurable Z)
    (m : EuclideanSpace ℝ (Fin n)) (σ : ℝ) (hσ : 0 < σ)
    (hLaw : HasLaw Z (multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) Psrc)
    (V : κ → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hOrth : OrthogonalFamily ℝ (fun k => V k) fun k => (V k).subtypeₗᵢ)
    (hComplete : iSup V = ⊤) :
    iIndepFun (fun k ω => (V k).starProjection (Z ω)) Psrc ∧
    (∀ k, HasLaw (fun ω => (V k).starProjection (Z ω))
      (multivariateGaussian ((V k).starProjection m)
        (σ ^ 2 • (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (V k).starProjection)) Psrc) ∧
    (∀ k, HasLaw (fun ω => ‖(V k).starProjection (Z ω - m)‖ ^ 2 / σ ^ 2)
      (chiSquareLaw (Module.finrank ℝ (V k))) Psrc) := by
  classical
  let P := cochranSubspaceProjectionFamily V
  let μ := multivariateGaussian m (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  obtain ⟨hself, hidem, horth, hsum, hrank, hsize⟩ :=
    cochran_orthogonal_decomposition_projection_data V hOrth hComplete
  obtain ⟨hIndep, _, _, _, hChi⟩ := cochran_isotropic_projection_family n m σ hσ P
    (fun k => Module.finrank ℝ (V k)) (fun k => Module.finrank ℝ ((V k)ᗮ))
    hself hidem horth hsum hrank hsize
  have hMeasP (k : κ) : Measurable (P k) := (P k).continuous.measurable
  refine ⟨?_, ?_, ?_⟩
  · change iIndepFun (fun k ω => P k (Z ω)) Psrc
    apply (iIndepFun_iff_map_fun_eq_pi_map (f := fun k ω => P k (Z ω)) (μ := Psrc)
      (fun k => ((hMeasP k).comp hZ).aemeasurable)).mpr
    have hi := hIndep.map_fun_eq_pi_map (fun k => (hMeasP k).aemeasurable)
    calc
      Psrc.map (fun ω k => P k (Z ω)) = (Psrc.map Z).map (fun x k => P k x) :=
        (Measure.map_map (measurable_pi_iff.mpr hMeasP) hZ).symm
      _ = Measure.pi (fun k => μ.map (P k)) := by rw [hLaw.map_eq]; exact hi
      _ = Measure.pi (fun k => Psrc.map (fun ω => P k (Z ω))) := by
        congr 1
        funext k
        rw [show μ = Psrc.map Z from hLaw.map_eq.symm, Measure.map_map (hMeasP k) hZ]
        rfl
  · intro k
    let A := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (P k)
    have hMatrix := orthogonal_projection_matrix_identities (P k) (hself k) (hidem k)
    have hCov : A * (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) * A.transpose = σ ^ 2 • A := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hMatrix.1, hMatrix.2]
    have hAP : matrixEuclideanMap A = P k := by
      rw [matrixEuclideanMap_eq_toEuclideanCLM]
      exact (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply (P k)
    have hAffine := vgcov_affine_canonical_law Z m.ofLp
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) (Matrix.PosSemidef.one.smul (sq_nonneg σ))
      (by simpa using hLaw) A 0
    refine ⟨((hMeasP k).comp hZ).aemeasurable, ?_⟩
    rw [hAP] at hAffine
    simp only [zero_add, WithLp.toLp_ofLp] at hAffine
    rw [hCov] at hAffine
    exact hAffine
  · intro k
    have hCanonical : HasLaw (fun x => ‖P k (x - m)‖ ^ 2 / σ ^ 2)
        (chiSquareLaw (Module.finrank ℝ (V k))) μ := ⟨by fun_prop, hChi k⟩
    exact hCanonical.comp hLaw

end ProSto.Gaussian
