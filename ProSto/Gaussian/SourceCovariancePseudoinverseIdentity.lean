import ProSto.Gaussian.SourceGaussianKernelAnnihilation
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-! French line 738. The spectral generalized inverse and the compatibility
identity for the actual covariance and cross-covariance of the observations. -/

open MeasureTheory ProbabilityTheory Matrix Unitary

namespace ProSto.Gaussian

/-- Invert each nonzero eigenvalue and set the zero eigenspace to zero. -/
noncomputable def covariancePseudoinverse {p : ℕ} (K : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ := cfc (fun t : ℝ => t⁻¹) K

/-- The real symmetric generalized inverse commutes with its matrix, inverts
its action on its image, and vanishes on its kernel. -/
theorem covariancePseudoinverse_properties {p : ℕ} (K : Matrix (Fin p) (Fin p) ℝ)
    (hs : K.IsHermitian) :
    let G := covariancePseudoinverse K
    G.transpose = G ∧ K * G = G * K ∧ K * G * K = K ∧ G * K * G = G ∧
      ∀ u, K.mulVec u = 0 → G.mulVec u = 0 := by
  let φ := conjStarAlgAut ℝ _ hs.eigenvectorUnitary
  let D := diagonal hs.eigenvalues
  let B := diagonal (fun i => (hs.eigenvalues i)⁻¹)
  let G := covariancePseudoinverse K
  have hK : K = φ D := by simpa [φ, D, Function.comp_def] using hs.spectral_theorem
  have hG : G = φ B := by
    simp [G, covariancePseudoinverse, hs.cfc_eq, Matrix.IsHermitian.cfc, φ, B, Function.comp_def]
  have hS : G.transpose = G := by
    rw [hG]
    change star (φ B) = φ B
    rw [← map_star]
    simp [B, Matrix.star_eq_conjTranspose]
  have hcomm : K * G = G * K := by
    rw [hK, hG, ← map_mul, ← map_mul]
    congr 1
    simp [D, B, diagonal_mul_diagonal, mul_comm]
  have hKGK : K * G * K = K := by
    rw [hK, hG, ← map_mul, ← map_mul]
    congr 1
    simp [D, B, diagonal_mul_diagonal]
  have hGKG : G * K * G = G := by
    rw [hK, hG, ← map_mul, ← map_mul]
    congr 1
    simp [D, B, diagonal_mul_diagonal]
    intro i
    by_cases hz : hs.eigenvalues i = 0 <;> simp [hz]
  refine ⟨hS, hcomm, hKGK, hGKG, fun u hu => ?_⟩
  calc
    G.mulVec u = ((G * G) * K).mulVec u := by rw [mul_assoc, ← hcomm, ← mul_assoc, hGKG]
    _ = 0 := by rw [← mulVec_mulVec, hu, mulVec_zero]

/-- Kernel containment implies the exact matrix identity K K⁺ C = C for
the original predictor covariance K and cross-covariance C. -/
theorem source_gaussian_pseudoinverse_cross_covariance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ} (X : Ω → EuclideanSpace ℝ (Fin p))
    (Y : Ω → EuclideanSpace ℝ (Fin q)) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    let K := sourceGaussianCovarianceBlock P X X
    let C := sourceGaussianCovarianceBlock P X Y
    LinearMap.ker K.mulVecLin ≤ LinearMap.ker C.transpose.mulVecLin ∧
      K * covariancePseudoinverse K * C = C := by
  let K := sourceGaussianCovarianceBlock P X X
  let C := sourceGaussianCovarianceBlock P X Y
  let G := covariancePseudoinverse K
  have hker (u : Fin p → ℝ) (hu : K.mulVec u = 0) : C.transpose.mulVec u = 0 :=
    (source_gaussian_covariance_kernel_annihilation P X Y hX hY u hu).2.2.2
  have hsym : K.transpose = K := by ext i j; exact covariance_comm _ _
  have hs : K.IsHermitian := by
    change K.conjTranspose = K
    simpa only [conjTranspose_eq_transpose_of_trivial] using hsym
  obtain ⟨hG, hcomm, hKGK, _, _⟩ := covariancePseudoinverse_properties K hs
  let D := 1 - G * K
  have hKD : K * D = 0 := by simp [D, mul_sub, ← mul_assoc, hKGK, G]
  have hCD : C.transpose * D = 0 := by
    ext i j
    have h := hker (D.col j) (by rw [← col_mul_eq_mulVec_col, hKD]; rfl)
    exact congrFun h i
  have h := congrArg Matrix.transpose hCD
  change (C.transpose * (1 - G * K)).transpose = (0 : Matrix (Fin q) (Fin p) ℝ).transpose at h
  rw [transpose_mul, transpose_sub, transpose_one, transpose_mul, hsym, hG,
    transpose_transpose, transpose_zero, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
  exact ⟨fun u hu => hker u hu, h.symm⟩

end ProSto.Gaussian
