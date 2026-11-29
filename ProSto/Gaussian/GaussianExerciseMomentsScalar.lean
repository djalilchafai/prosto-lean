import ProSto.Gaussian.WickScalarGaussianMoments

/-! The complete scalar Moments item, exovg.tex:40–41. All natural orders
include zero; the usual (-1)!!=1 convention is represented by 0!!=1 at p=0.
Integrability comes from the actual Gaussian exponential moments. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace ProSto.Gaussian

theorem gaussianExerciseMoments_integrable (m : ℝ) (v : ℝ≥0) (p : ℕ) :
    Integrable (fun x : ℝ => x^p) (gaussianReal m v) :=
  integrable_pow_of_mem_interior_integrableExpSet (by simp) p

theorem gaussianExerciseMoments_odd (v : ℝ≥0) (n : ℕ) :
    (∫ x : ℝ, x^(2*n+1) ∂gaussianReal 0 v) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega,
      wick_gaussianReal_moment_succ_two,ih,mul_zero]

theorem gaussianExerciseMoments_standard (p : ℕ) :
    (∫ x : ℝ, x^p ∂gaussianReal 0 1) =
      if Even p then (Nat.doubleFactorial (p-1) : ℝ) else 0 := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨n,hn⟩ := he
    have hp : p=2*n := by omega
    subst p
    simpa [two_mul] using wick_gaussianReal_even_moment 1 n
  · obtain ⟨n,hn⟩ := ho
    have hp : p=2*n+1 := by omega
    subst p
    simpa using gaussianExerciseMoments_odd 1 n

end ProSto.Gaussian
