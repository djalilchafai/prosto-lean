import ProSto.Gaussian.GaussianDensityCanonical
import Mathlib.Probability.Density

/-! Lebesgue densities of Gaussian vectors in `ch-gaussiennes.tex`, lines 224–230. -/

open MeasureTheory ProbabilityTheory InnerProductSpace

namespace ProSto.Gaussian

/-- An original random vector with positive semidefinite Gaussian covariance has
a Lebesgue density precisely when its covariance matrix is invertible. -/
theorem gaussian_vector_hasPDF_iff_invertible
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin n)) (m : EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m K) P) :
    HasPDF X P volume ↔ IsUnit K := by
  rw [hasPDF_iff_of_aemeasurable hX.aemeasurable, hX.map_eq,
    and_iff_right (inferInstance : (multivariateGaussian m K).HaveLebesgueDecomposition volume)]
  exact multivariateGaussian_absolutelyContinuous_iff_isUnit m K hK

/-- The printed formula is an explicit density of the law of X and agrees
almost everywhere with its Radon–Nikodym probability density function. -/
theorem gaussian_vector_invertible_pdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin n)) (m : EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosSemidef) (hUnit : IsUnit K)
    (hX : HasLaw X (multivariateGaussian m K) P) :
    let f := fun x => ENNReal.ofReal
      (Real.exp (-inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) K⁻¹ (x - m)) (x - m) / 2) /
        Real.sqrt ((2 * Real.pi) ^ n * K.det))
    P.map X = volume.withDensity f ∧ pdf X P volume =ᵐ[volume] f := by
  let f := fun x => ENNReal.ofReal
    (Real.exp (-inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) K⁻¹ (x - m)) (x - m) / 2) /
      Real.sqrt ((2 * Real.pi) ^ n * K.det))
  have hf : Measurable f := by unfold f; fun_prop
  have heq : P.map X = volume.withDensity f :=
    hX.map_eq.trans (multivariateGaussian_source_density m K hK hUnit)
  let _ := (gaussian_vector_hasPDF_iff_invertible X m K hK hX).mpr hUnit
  exact ⟨heq, (pdf.eq_of_map_eq_withDensity' f hf.aemeasurable).mp heq⟩

end ProSto.Gaussian
