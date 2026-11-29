import ProSto.Gaussian.SphereGaussianBlockLimit
import ProSto.Gaussian.SphereGaussianSurfaceLaw

/-! Exact literal normalization sqrt(n) Z / |Z| and projection onto the first
k coordinates. A zero padding defines projections even when n<k; the source
limit only uses n≥k. All inverses are totalized, including a zero Gaussian
prefix; the law calculation handles that null event rather than excluding it
by a pointwise hypothesis. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Gaussian

def sphereGaussianProjection (k n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i => if h : i.val < n then x ⟨i.val, h⟩ else 0)

theorem sphereGaussianProjection_measurable (k n : ℕ) :
    Measurable (sphereGaussianProjection k n) := by
  unfold sphereGaussianProjection
  apply (WithLp.measurable_toLp 2 _).comp
  apply measurable_pi_lambda
  intro i
  split_ifs <;> fun_prop

theorem sphereGaussian_square_average_norm
    (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sphereGaussianSquareAverage Z n ω = ‖sphereGaussianBlock Z n ω‖ ^ 2 / (n : ℝ) := by
  simp only [sphereGaussianSquareAverage, sphereGaussianBlock, EuclideanSpace.real_norm_sq_eq,
    WithLp.ofLp_toLp]
  exact congrArg (fun a : ℝ => a / (n : ℝ))
    (Fin.sum_univ_eq_sum_range (fun i => Z i ω ^ 2) n).symm

theorem sphereGaussian_normalized_block_eq_projection
    (Z : ℕ → Ω → ℝ) (k n : ℕ) (hkn : k ≤ n) (ω : Ω) :
    sphereGaussianNormalizedBlock Z k n ω =
      sphereGaussianProjection k n (sphereGaussianScaledDirection n (sphereGaussianBlock Z n ω)) := by
  have hs : Real.sqrt (sphereGaussianSquareAverage Z n ω) =
      ‖sphereGaussianBlock Z n ω‖ / Real.sqrt n := by
    rw [sphereGaussian_square_average_norm, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  ext i
  have hi : i.val < n := lt_of_lt_of_le i.isLt hkn
  simp [sphereGaussianNormalizedBlock, sphereGaussianProjection, sphereGaussianScaledDirection,
    sphereGaussianDirection, sphereGaussianBlock, hs, hi, inv_div, div_eq_mul_inv,
    mul_assoc]

theorem sphereGaussian_normalized_prefix_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (n : ℕ) :
    HasLaw (fun ω => sphereGaussianScaledDirection n (sphereGaussianBlock Z n ω))
      (sphereGaussianSurfaceLaw n) P := by
  have hblock := sphereGaussian_block_hasLaw P Z hi hZ n
  rw [multivariateGaussian_zero_one] at hblock
  have hs : HasLaw (sphereGaussianScaledDirection n) (sphereGaussianSurfaceLaw n)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨(sphereGaussianScaledDirection_measurable n).aemeasurable,
      sphereGaussian_scaled_direction_law n⟩
  exact hs.comp hblock

end ProSto.Gaussian
