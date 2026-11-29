import ProSto.Gaussian.GaussianSimulationFullSourceTheorem
import ProSto.Gaussian.SourceGaussianSpectralFactor
import ProSto.Gaussian.VgcovSourceIndependence

/-! Covariance realization, including both choices of factor in French lines 56–64. -/
open MeasureTheory ProbabilityTheory Matrix
noncomputable section
namespace ProSto.Gaussian

/-- A positive semidefinite matrix is an actual coordinate covariance matrix,
including the singular case. The displayed symmetric spectral square root
and the lower triangular Cholesky factor both realize the required Gram matrix. -/
theorem source_psd_covariance_realization {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.PosSemidef) :
    let O := (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let d := hK.isHermitian.eigenvalues
    let A := O * diagonal (fun i => Real.sqrt (d i)) * O.transpose
    let L := gaussianSimulationCholesky K
    let P := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
    let X := gaussianSimulationDraw 0 L
    O.transpose * O = 1 ∧ O * O.transpose = 1 ∧ (∀ i, 0 ≤ d i) ∧
      K = O * diagonal d * O.transpose ∧ A.transpose = A ∧ A * A.transpose = K ∧
      (∀ i j, i < j → L i j = 0) ∧ (∀ i, 0 ≤ L i i) ∧ L * L.transpose = K ∧
      HasLaw X (multivariateGaussian 0 K) P ∧ (∀ i j, covariance (fun z => X z i)
        (fun z => X z j) P = K i j) := by
  let O : Matrix (Fin n) (Fin n) ℝ := hK.isHermitian.eigenvectorUnitary
  let d := hK.isHermitian.eigenvalues
  let B := O * diagonal (fun i => Real.sqrt (d i))
  have horth : O.transpose * O = 1 ∧ O * O.transpose = 1 := by
    have hu : star O * O = 1 ∧ O * star O = 1 := hK.isHermitian.eigenvectorUnitary.property
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using hu
  have hspec : K = O * diagonal d * O.transpose := by
    simpa [O,d,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,Function.comp_def] using hK.isHermitian.spectral_theorem
  have hs : (B * O.transpose).transpose = B * O.transpose := by
    simp only [B,transpose_mul,transpose_transpose,diagonal_transpose,mul_assoc]
  have hA : (B * O.transpose) * (B * O.transpose).transpose = K := by
    rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc (B * O.transpose) O B.transpose,
      Matrix.mul_assoc B O.transpose O,horth.1,mul_one]
    exact gaussian_spectral_factor K hK
  obtain ⟨htri,hdiag,hL⟩ := gaussianSimulationCholesky_properties K hK
  have hX := gaussianSimulation_product_model 0 K hK
  exact ⟨horth.1,horth.2,hK.eigenvalues_nonneg,hspec,hs,hA,htri,hdiag,hL,hX,
    canonicalGaussian_coordinate_covariance _ _ K hK hX⟩

end ProSto.Gaussian
