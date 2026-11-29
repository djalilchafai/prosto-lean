import Mathlib

/-! Explicit domain for the domain-resolved IBP companion of exovg.tex:42–50.
The course does not define “croissance lente”. Here f and f′ each have a
polynomial bound; this convention is named explicitly, not silently attributed
to the literal text. The f-only reading remains a separate classification issue. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

def GaussianExerciseSteinPolynomialGrowth (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ x, |f x| ≤ C*(1+|x|)^k

structure GaussianExerciseSteinTest (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  growth : GaussianExerciseSteinPolynomialGrowth f
  derivative_growth : GaussianExerciseSteinPolynomialGrowth (deriv f)

theorem gaussianExerciseStein_growth_mul_id {f : ℝ → ℝ}
    (hf : GaussianExerciseSteinPolynomialGrowth f) :
    GaussianExerciseSteinPolynomialGrowth (fun x => x*f x) := by
  obtain ⟨C,hC,k,hk⟩ := hf
  refine ⟨C,hC,k+1,fun x => ?_⟩
  calc
    |x*f x| = |x| *|f x| := abs_mul _ _
    _ ≤ |x| *(C*(1+|x|)^k) := mul_le_mul_of_nonneg_left (hk x) (abs_nonneg _)
    _ ≤ (1+|x|)*(C*(1+|x|)^k) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = C*(1+|x|)^(k+1) := by ring

theorem gaussianExerciseStein_polynomial_bound_integrable (k : ℕ) :
    Integrable (fun x : ℝ => (1+|x|)^k) (gaussianReal 0 1) := by
  have hp (j : ℕ) : Integrable (fun x : ℝ => |x|^j) (gaussianReal 0 1) :=
    integrable_pow_abs_of_mem_interior_integrableExpSet (by simp) j
  have he : (fun x : ℝ => (1+|x|)^k) =
      fun x => ∑ j ∈ Finset.range (k+1), |x|^j * (k.choose j : ℝ) := by
    funext x
    simpa [mul_comm,add_comm] using add_pow (|x|) (1:ℝ) k
  rw [he]
  exact integrable_finsetSum _ (fun j hj => (hp j).mul_const _)

theorem gaussianExerciseStein_growth_integrable {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (gaussianReal 0 1))
    (hg : GaussianExerciseSteinPolynomialGrowth f) : Integrable f (gaussianReal 0 1) := by
  obtain ⟨C,hC,k,hk⟩ := hg
  exact ((gaussianExerciseStein_polynomial_bound_integrable k).const_mul C).mono' hf
    (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hk x))

end ProSto.Gaussian
