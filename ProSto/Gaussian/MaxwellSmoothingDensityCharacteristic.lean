import ProSto.Gaussian.MaxwellIsotropicGaussianDensity
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Characteristic function supplied by Maxwell's smoothed radial density

Source: `ch-gaussiennes.tex:435–440`. After the smooth radial argument and
normalization identify the density of the regularized law with an isotropic
Gaussian product, this file computes its characteristic function from the
product measure and the one-dimensional Gaussian characteristic function.
The equality of the regularized law with the displayed radial density remains
an explicit interface: deriving smoothness, positivity, radiality, and
product structure from convolution is a separate source step.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The characteristic function of the isotropic Gaussian product obtained
from Maxwell's normalized radial profile. The premise is the explicit
source-stage density identity on coordinate space; the Gaussian law and its
characteristic function are derived from `maxwell_radial_density_measure_eq_pi_gaussianReal`.
-/
theorem maxwell_radial_density_characteristic_function
    {n : ℕ} (hn : 2 ≤ n) (a b : ℝ) (ha : a < 0)
    (hNorm : Real.exp b = ((-a / Real.pi) ^ ((n : ℝ) / 2)))
    (μSmooth : Measure (Fin n → ℝ))
    (hDensity : μSmooth = volume.withDensity
      (fun x : Fin n → ℝ => ENNReal.ofReal
        (Real.exp (a * (∑ i : Fin n, (x i) ^ 2) + b)))) :
    ∀ t : EuclideanSpace ℝ (Fin n),
      charFun (μSmooth.map (WithLp.toLp 2)) t =
        Complex.exp (-((maxwellIsotropicVariance a ha : ℝ) * ‖t‖ ^ 2) / 2) := by
  intro t
  rw [hDensity,
    maxwell_radial_density_measure_eq_pi_gaussianReal hn a b ha hNorm]
  simp_rw [charFun_pi, charFun_gaussianReal, ← Complex.exp_sum,
    ← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq]
  simp only [Complex.ofReal_zero, mul_zero, neg_div]
  push_cast
  simp only [zero_mul, zero_sub, Finset.sum_neg_distrib]
  congr 1
  apply congrArg Neg.neg
  rw [Finset.mul_sum, ← Finset.sum_div]

/-- A standard Gaussian noise variable has the characteristic function at
`εt` used in the source quotient. -/
theorem maxwell_standard_noise_characteristic_function
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (ε : ℝ) (t : E) :
    charFun (stdGaussian E) (ε • t) =
      Complex.exp (-ε ^ 2 * ‖t‖ ^ 2 / 2) := by
  rw [charFun_stdGaussian]
  rw [norm_smul, Real.norm_eq_abs]
  congr 1
  rw [Complex.ofReal_mul, mul_pow]
  rw [← Complex.ofReal_pow]
  have hAbs : (|ε| : ℝ) ^ 2 = ε ^ 2 := sq_abs ε
  rw [hAbs]
  push_cast
  ring

end ProSto.Gaussian
