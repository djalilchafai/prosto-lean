import ProSto.Gaussian.CochranAffineStandardization
import ProSto.Gaussian.CochranSampleCorollary

/-!
# The vector law of an iid Gaussian sample

Source: `ch-gaussiennes.tex:344–369`. The sample coordinates are independent
with the same scalar Gaussian law, so their vector law is the finite product
of those scalar laws. Identifying that product with the isotropic multivariate
Gaussian supplies the input used by the Cochran sample corollaries.
-/

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder

namespace ProSto.Gaussian

/-- The law of an iid scalar Gaussian sample is the multivariate isotropic
Gaussian law used in the course's Cochran corollary. Independence is represented
by the finite-family `iIndepFun` hypothesis, and the one-coordinate laws are
explicit. -/
theorem cochran_iidGaussian_sampleVector_law
    {n : ℕ} (m σ : ℝ) (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Fin n → Ω → ℝ)
    (hMeasurable : ∀ i, Measurable (X i))
    (hIndependent : iIndepFun X P)
    (hMarginal : ∀ i,
      HasLaw (X i) (gaussianReal m ((σ ^ 2 : ℝ).toNNReal)) P) :
    P.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X i ω)) =
      multivariateGaussian (m • cochranOnesVector n)
        (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let v : NNReal := (σ ^ 2 : ℝ).toNNReal
  let b : E := m • cochranOnesVector n
  let A : E →L[ℝ] E := σ • (1 : E →L[ℝ] E)
  let affine : E → E := fun x => b + A x
  have hScalarMap : (gaussianReal 0 1).map (fun x : ℝ => m + σ * x) =
      gaussianReal m v := by
    have hmul : (gaussianReal 0 1).map (fun x : ℝ => σ * x) =
        gaussianReal 0 v := by
      rw [gaussianReal_map_const_mul]
      apply gaussianReal_ext_iff.mpr
      constructor
      · simp
      · apply Subtype.ext
        simp [v, Real.toNNReal_of_nonneg (sq_nonneg σ)]
    rw [show (fun x : ℝ => m + σ * x) =
        (fun y : ℝ => m + y) ∘ (fun x : ℝ => σ * x) by
          funext x
          rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), hmul,
      gaussianReal_map_const_add]
    simp [v]
  have hProductMap :
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
          (fun x i => m + σ * x i) =
        Measure.pi (fun _ : Fin n => gaussianReal m v) := by
    simpa [hScalarMap] using
      (Measure.pi_map_pi
        (μ := fun _ : Fin n => gaussianReal 0 1)
        (f := fun _ : Fin n => fun x : ℝ => m + σ * x)
        (fun _ => by fun_prop))
  have hVectorMap :
      P.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X i ω)) =
        (Measure.pi (fun _ : Fin n => gaussianReal m v)).map (WithLp.toLp 2) := by
    have hVecMeas : Measurable (fun ω => fun i : Fin n => X i ω) :=
      measurable_pi_iff.mpr fun i => hMeasurable i
    calc
      P.map (fun ω => WithLp.toLp 2 (fun i : Fin n => X i ω)) =
          (P.map (fun ω => fun i : Fin n => X i ω)).map (WithLp.toLp 2) := by
            change P.map ((WithLp.toLp 2) ∘ (fun ω => fun i : Fin n => X i ω)) = _
            exact (Measure.map_map (by fun_prop) hVecMeas).symm
      _ = (Measure.pi (fun _ : Fin n => gaussianReal m v)).map
          (WithLp.toLp 2) := by
            rw [iIndepFun.map_fun_eq_pi_map
              (fun i => (hMarginal i).aemeasurable) hIndependent]
            simp_rw [(hMarginal _).map_eq]
            simp [v]
  let candidate : Measure E := (stdGaussian E).map affine
  have hPiToCandidate :
      (Measure.pi (fun _ : Fin n => gaussianReal m v)).map (WithLp.toLp 2) =
        candidate := by
    calc
      (Measure.pi (fun _ : Fin n => gaussianReal m v)).map (WithLp.toLp 2) =
          (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
            (fun x => WithLp.toLp 2 (fun i => m + σ * x i)) := by
              rw [← hProductMap]
              exact Measure.map_map (by fun_prop) (by fun_prop)
      _ = (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
            (affine ∘ WithLp.toLp 2) := by
              congr 1
              funext x
              apply WithLp.ofLp_injective
              ext i
              change m + σ * x i =
                ((b + A (WithLp.toLp 2 x)).ofLp i)
              rw [WithLp.ofLp_add]
              simp [A, b, cochranOnesVector_apply]
              rw [WithLp.ofLp_smul]
              simp
      _ = ((Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
            (WithLp.toLp 2)).map affine := by
              exact (Measure.map_map (by fun_prop) (by fun_prop)).symm
      _ = candidate := by
              rw [map_pi_eq_stdGaussian]
  have hTarget : candidate =
      multivariateGaussian b (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    let S : Matrix (Fin n) (Fin n) ℝ := σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)
    have hS : S.PosSemidef := by
      rw [show S = Matrix.diagonal (fun _ : Fin n => σ ^ 2) by
        ext i j
        by_cases hij : i = j
        · subst j
          simp [S]
        · simp [S, hij]]
      apply Matrix.PosSemidef.diagonal
      intro i
      positivity
    have hMean : candidate[id] = b := by
      change ∫ x, x ∂(stdGaussian E).map affine = b
      rw [show affine = fun x => b + A x by rfl, mean_affine_map A b,
        integral_id_stdGaussian]
      simp [A]
    have hCovCandidate (u w : E) :
        covarianceBilin candidate u w = σ ^ 2 * inner ℝ u w := by
      have hAdj (x : E) : A.adjoint x = σ • x := by
        apply ext_inner_left ℝ
        intro z
        calc
          inner ℝ z (A.adjoint x) = inner ℝ (A z) x := by
            rw [ContinuousLinearMap.adjoint_inner_right]
          _ = inner ℝ z (σ • x) := by
            simp [A, inner_smul_left, inner_smul_right, real_inner_comm]
      rw [show candidate = (stdGaussian E).map affine by rfl,
        show affine = fun x => b + A x by rfl,
        covariance_affine_map A b u w, covarianceBilin_stdGaussian]
      rw [hAdj, hAdj, innerSL_apply_apply ℝ]
      simp [inner_smul_left, inner_smul_right]
      ring_nf
    have hCovTarget (u w : E) :
        covarianceBilin (multivariateGaussian b S) u w =
          σ ^ 2 * inner ℝ u w := by
      rw [covarianceBilin_multivariateGaussian hS]
      rw [show S = σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) by rfl,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct_comm, mul_comm]
    have hGaussian : IsGaussian candidate := by
      change IsGaussian ((stdGaussian E).map (fun x => b + A x))
      exact (affine_image_hasGaussianLaw IsGaussian.hasGaussianLaw_id A b).isGaussian_map
    have hTargetGaussian :
        IsGaussian (multivariateGaussian b S) := inferInstance
    letI : IsGaussian (multivariateGaussian b S) := hTargetGaussian
    have hMeanEq : candidate[id] = (multivariateGaussian b S)[id] := by
      calc
        candidate[id] = b := hMean
        _ = (multivariateGaussian b S)[id] := by
          change b = ∫ x, id x ∂multivariateGaussian b S
          symm
          simpa using (integral_id_multivariateGaussian :
            ∫ x, x ∂multivariateGaussian b S = b)
    have hCovEq : covarianceBilin candidate =
        covarianceBilin (multivariateGaussian b S) := by
      ext u w
      rw [hCovCandidate, hCovTarget]
    have hEq := hGaussian.ext hMeanEq hCovEq
    simpa [S] using hEq
  rw [hVectorMap, hPiToCandidate, hTarget]

end ProSto.Gaussian
