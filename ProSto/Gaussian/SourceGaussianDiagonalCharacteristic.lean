import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.CharacteristicFunction

/-! The explicit scalar characteristic factors and their implication for
independence in `ch-gaussiennes.tex`, lines 206–216. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

namespace ProSto.Gaussian

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}

/-- The diagonal quadratic form gives the sum of the scalar exponents. Thus
the joint characteristic function is the product of the displayed Gaussian
factors and the product of the original coordinates' characteristic functions. -/
theorem gaussian_diagonal_characteristic_factors (m : EuclideanSpace ℝ ι) (σ : ι → ℝ)
    (hX : HasLaw X (multivariateGaussian m (Matrix.diagonal (fun i => σ i ^ 2))) P)
    (t : EuclideanSpace ℝ ι) :
    let e := fun i => (t i : ℂ) * m i * Complex.I - (σ i : ℂ) ^ 2 * (t i : ℂ) ^ 2 / 2
    charFun (P.map X) t = Complex.exp (∑ i, e i) ∧
      charFun (P.map X) t = ∏ i, Complex.exp (e i) ∧
      charFun (P.map X) t = ∏ i, charFun (P.map (fun ω => X ω i)) (t i) := by
  let K := Matrix.diagonal (fun i => σ i ^ 2)
  have hK : K.PosSemidef := Matrix.PosSemidef.diagonal (fun i => sq_nonneg (σ i))
  have hmean : inner ℝ t m = ∑ i, t i * m i := by
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hvar : t.ofLp ⬝ᵥ K *ᵥ t.ofLp = ∑ i, σ i ^ 2 * t i ^ 2 := by
    simp only [K, dotProduct, mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  dsimp only
  have hsum : charFun (P.map X) t = Complex.exp (∑ i,
      ((t i : ℂ) * m i * Complex.I - (σ i : ℂ) ^ 2 * (t i : ℂ) ^ 2 / 2)) := by
    rw [hX.map_eq, charFun_multivariateGaussian hK, hmean, hvar]
    congr 1
    push_cast
    simp [Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
  refine ⟨hsum, hsum.trans (Complex.exp_sum _ _), ?_⟩
  rw [hsum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  have hcoord := (measurePreserving_eval_multivariateGaussian (μ := m) hK (i := i)).hasLaw.comp hX
  have he : P.map (fun ω => X ω i) = gaussianReal (m i) (K i i).toNNReal := hcoord.map_eq
  rw [he, charFun_gaussianReal]
  simp [K, Real.coe_toNNReal _ (sq_nonneg (σ i))]

/-- Mutual independence follows by applying the characteristic-function
criterion to the original finite family, including zero-variance coordinates. -/
theorem gaussian_diagonal_independence_by_characteristic
    (m : EuclideanSpace ℝ ι) (σ : ι → ℝ)
    (hX : HasLaw X (multivariateGaussian m (Matrix.diagonal (fun i => σ i ^ 2))) P) :
    iIndepFun (fun i ω => X ω i) P := by
  have := hX.isProbabilityMeasure
  have hm (i : ι) : AEMeasurable (fun ω => X ω i) P :=
    (show Measurable (fun x : EuclideanSpace ℝ ι => x i) by fun_prop).comp_aemeasurable
      hX.aemeasurable
  apply (iIndepFun_iff_charFun_pi hm).mpr
  exact fun t => (gaussian_diagonal_characteristic_factors m σ hX t).2.2

end ProSto.Gaussian
