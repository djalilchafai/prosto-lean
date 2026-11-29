import ProSto.Basics.StableLevyFourierFactorMartingale

/-! Exact Fourier product identity for the actual cumulative sums and
actual cumulative durations. No path reconstruction is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevy_fourier_product_identity {Ω : Type*} (X : ℕ → Ω → ℝ)
    (α p θ : ℝ) (d : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) :
    stableLevyIndependentProduct X (fun j => stableLevyFourierFactor α p θ (d j)) n ω =
      Complex.exp (-((∑ j : Fin n, (d j.val : ℝ) : ℝ) : ℂ)*
        stableLevyContinuousCharacteristicExponent α p θ)*
      Complex.exp (((θ*(∑ j : Fin n, X j.val ω) : ℝ) : ℂ)*Complex.I) := by
  unfold stableLevyIndependentProduct stableLevyFourierFactor
  rw [Finset.prod_mul_distrib,← Complex.exp_sum,← Complex.exp_sum]
  congr 1
  · congr 1
    push_cast
    rw [← Finset.sum_mul,Finset.sum_neg_distrib]
  · congr 1
    push_cast
    rw [Finset.mul_sum,Finset.sum_mul]

end ProSto.Basics
