import ProSto.Gaussian.CochranChiSquareMean
import Mathlib.Probability.HasLaw

/-! The chi-square random variable and its mean in `ch-gaussiennes.tex`,
lines 308–310. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}

/-- Independent standard normal observations on the given space form a
standard Gaussian vector, and their sum of squares has the chi-square law. -/
theorem iid_standard_gaussian_sum_sq_hasLaw
    {Z : Fin n → Ω → ℝ} (hI : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) :
    HasLaw (fun ω => WithLp.toLp 2 (fun i => Z i ω)) (multivariateGaussian 0 1) P ∧
      HasLaw (fun ω => ∑ i, Z i ω ^ 2) (chiSquareLaw n) P := by
  let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  have hjoint : HasLaw (fun ω i => Z i ω) μ P := hI.hasLaw_pi hZ
  constructor
  · rw [multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian]
    exact (hasLaw_map (show AEMeasurable (WithLp.toLp 2) μ by fun_prop)).comp hjoint
  · rw [chiSquareLaw_eq_product_sum_squares]
    have hs : Measurable (fun x : Fin n → ℝ => ∑ i, x i ^ 2) := by fun_prop
    exact (hasLaw_map hs.aemeasurable).comp hjoint

/-- The squared Euclidean norm of any standard Gaussian vector has the same
chi-square law on its original probability space. -/
theorem standard_gaussian_norm_sq_hasLaw {Z : Ω → EuclideanSpace ℝ (Fin n)}
    (hZ : HasLaw Z (multivariateGaussian 0 1) P) :
    HasLaw (fun ω => ‖Z ω‖ ^ 2) (chiSquareLaw n) P := by
  rw [multivariateGaussian_zero_one] at hZ
  exact (hasLaw_map (show AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2)
    (stdGaussian _) by fun_prop)).comp hZ

/-- Every random variable having the course chi-square law is integrable
and has mean equal to its number of degrees of freedom. -/
theorem chi_square_random_variable_integrable_mean {Y : Ω → ℝ}
    (hY : HasLaw Y (chiSquareLaw n) P) :
    Integrable Y P ∧ (∫ ω, Y ω ∂P) = n := by
  refine ⟨hY.integrable ?_, hY.integral_eq.trans (integral_id_chiSquareLaw n)⟩
  unfold chiSquareLaw
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  have h : MemLp id (2 : ℕ) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    simpa using (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin n))))
  exact h.integrable_norm_pow' (p := 2)

end ProSto.Gaussian
