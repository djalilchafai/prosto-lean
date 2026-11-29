import ProSto.Gaussian.StandardGaussianNormalizer
import ProSto.Gaussian.StandardGaussianExponent
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Product density of the standard Gaussian coordinates

Source: `ch-gaussiennes.tex`, proof of `gaudens`, lines 243–245. The course
multiplies the one-dimensional standard Gaussian densities and regroups their
normalizing constants and exponential factors. The resulting pointwise density
identity is proved here from the previously isolated product identities. This
module does not identify the product Gaussian measure with this density.
-/

namespace ProSto.Gaussian

open ProbabilityTheory

/-- The product of the one-dimensional standard Gaussian densities is the
usual radial density factor on the finite coordinate space. This is the
pointwise factorization used before the affine change of variables in
`gaudens`. -/
theorem standard_gaussian_pdf_product
    {n : ℕ} (x : Fin n → ℝ) :
    (∏ i, gaussianPDFReal 0 1 (x i)) =
      (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
        Real.exp (-(∑ i, (x i) ^ 2) / 2) := by
  have hbase : 0 < 2 * Real.pi := by positivity
  have hnormalizer :
      (∏ _i : Fin n, (2 * Real.pi) ^ (-(1 : ℝ) / 2)) =
        (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) :=
    standard_gaussian_normalizer_product
  calc
    (∏ i, gaussianPDFReal 0 1 (x i)) =
        ∏ i : Fin n,
          ((2 * Real.pi) ^ (-(1 : ℝ) / 2) *
            Real.exp (-((x i) ^ 2) / 2)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [gaussianPDFReal]
      have hroot : (Real.sqrt (2 * Real.pi))⁻¹ =
          (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow]
        rw [← Real.rpow_neg_one, ← Real.rpow_mul hbase.le]
        congr 1 <;> ring
      simp only [NNReal.coe_one, mul_one, sub_zero, hroot]
    _ =
        (∏ _i : Fin n, (2 * Real.pi) ^ (-(1 : ℝ) / 2)) *
          ∏ i : Fin n, Real.exp (-((x i) ^ 2) / 2) :=
      Finset.prod_mul_distrib
    _ = (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
          Real.exp (-(∑ i, (x i) ^ 2) / 2) := by
      rw [hnormalizer, standard_gaussian_exponential_product]

end ProSto.Gaussian
