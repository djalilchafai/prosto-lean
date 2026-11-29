import ProSto.Gaussian.GaussianVectorDefinition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Higher cumulants of real projections of a Gaussian vector, as in
`ch-gaussiennes.tex` lines 106–107. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped RealInnerProductSpace NNReal

namespace ProSto.Gaussian

/-- Every projection of a vector satisfying the source characteristic-function
formula has zero cumulants of order greater than two. Cumulants are the
derivatives at zero of the logarithm of the moment-generating function. -/
theorem gaussian_projection_higher_cumulants
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → EuclideanSpace ℝ ι)
    (hX : Measurable X) {m : EuclideanSpace ℝ ι} {K : Matrix ι ι ℝ}
    (h : GaussianCharacteristicParameters (P.map X) m K)
    (t : EuclideanSpace ℝ ι) (k : ℕ) (hk : 2 < k) :
    iteratedDeriv k (cgf (fun ω => inner ℝ t (X ω)) P) 0 = 0 := by
  obtain ⟨a, v, hproj⟩ := (gaussianRandomVector_three_clauses P X hX).1.mpr ⟨m, K, h⟩ t
  have hcgf : cgf (fun ω => inner ℝ t (X ω)) P =
      fun s : ℝ => a * s ^ 1 + ((v : ℝ) / 2) * s ^ 2 := by
    funext s
    rw [cgf_gaussianReal hproj]
    ring
  rw [hcgf, iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_pow_zero, iteratedDeriv_fun_pow_zero]
  simp [show k ≠ 1 by omega, show k ≠ 2 by omega]

end ProSto.Gaussian
