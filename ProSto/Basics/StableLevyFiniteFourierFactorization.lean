import ProSto.Basics.StableLevyRealVectorFourierIntegral

/-! Exact finite Fourier product factorization for actual sums of real
increment vectors. Empty band and observation families are included. -/
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevy_finite_fourier_factorization {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (θ : κ → ℝ) :
    (∏ j : κ,Complex.exp (((((∑ l : ι,A l j)*θ j) : ℝ) : ℂ)*Complex.I)) =
      ∏ l : ι,∏ j : κ,Complex.exp ((((A l j*θ j) : ℝ) : ℂ)*Complex.I) := by
  have he (j : κ) : (((((∑ l : ι,A l j)*θ j) : ℝ) : ℂ)*Complex.I) =
      ∑ l : ι,((((A l j*θ j) : ℝ) : ℂ)*Complex.I) := by
    push_cast
    rw [Finset.sum_mul,Finset.sum_mul]
  simp_rw [he,Complex.exp_sum]
  exact Finset.prod_comm

end ProSto.Basics
