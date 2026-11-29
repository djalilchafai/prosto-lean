import ProSto.Gaussian.GaussianDensityInvertible
import Mathlib.Probability.Density

/-! The product identity and radial Lebesgue density of the standard
Gaussian vector in `ch-gaussiennes.tex`, lines 236–237. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- On the original probability space, the distribution of a standard
Gaussian vector is both the Euclidean realization of the coordinate product
and Lebesgue measure with the radial density. The displayed radial function
is a version of the probability density of the original random vector. -/
theorem standard_gaussian_vector_product_radial_pdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX : HasLaw X (multivariateGaussian 0 1) P) :
    let f := fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
    P.map X = (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (WithLp.toLp 2) ∧
      P.map X = volume.withDensity f ∧ pdf X P volume =ᵐ[volume] f := by
  let f := fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal
    ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
  have hstd : P.map X = stdGaussian (EuclideanSpace ℝ (Fin n)) :=
    hX.map_eq.trans multivariateGaussian_zero_one
  have hd : P.map X = volume.withDensity f := hstd.trans (by
    simpa only [Fintype.card_fin, f] using standard_gaussian_euclidean_has_density n)
  have hf : Measurable f := by unfold f; fun_prop
  have hpdf : HasPDF X P volume := (hasPDF_iff_of_aemeasurable hX.aemeasurable).mpr (by
    rw [hd]
    exact ⟨inferInstance, withDensity_absolutelyContinuous _ _⟩)
  exact ⟨hstd.trans map_pi_eq_stdGaussian.symm, hd,
    (pdf.eq_of_map_eq_withDensity' f hf.aemeasurable).mp hd⟩

end ProSto.Gaussian
