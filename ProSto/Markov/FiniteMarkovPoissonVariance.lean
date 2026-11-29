import ProSto.Markov.FiniteMarkovInvariantMean

/-! Literal source covariance/Poisson variance: P(g²)−(Pg)² is the
nonnegative row variance, and its actual invariant mean is σ²(f). -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

def finiteMarkovStepVariance (K : E → E → ℝ) (g : E → ℝ) (x : E) : ℝ :=
  finiteMarkovOperator K (fun y => (g y)^2) x-(finiteMarkovOperator K g x)^2

def finiteMarkovPoissonVariance (K : E → E → ℝ) (μ : Measure E) (g : E → ℝ) : ℝ :=
  finiteMarkovMean μ (finiteMarkovStepVariance K g)

theorem finiteMarkovStepVariance_eq_centered_square (K : E → E → ℝ)
    (hrow : ∀ x,∑' y,K x y=1) (g : E → ℝ) (x : E) :
    finiteMarkovStepVariance K g x=∑ y,K x y*(g y-finiteMarkovOperator K g x)^2 := by
  let m := finiteMarkovOperator K g x
  have hr : (∑ y,K x y)=1 := by simpa only [tsum_fintype] using hrow x
  have hm : (∑ y,K x y*g y)=m := rfl
  have he (y : E) : K x y*(g y-m)^2=K x y*(g y)^2-2*m*(K x y*g y)+m^2*K x y := by ring
  change finiteMarkovOperator K (fun y => (g y)^2) x-m^2=∑ y,K x y*(g y-m)^2
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  change finiteMarkovOperator K (fun y => (g y)^2) x-m^2=
    (∑ y,K x y*(g y)^2)-2*m*(∑ y,K x y*g y)+m^2*(∑ y,K x y)
  rw [hr,hm]
  simp only [finiteMarkovOperator_apply]
  ring

theorem finiteMarkovStepVariance_nonneg (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1) (g : E → ℝ) (x : E) :
    0≤finiteMarkovStepVariance K g x := by
  rw [finiteMarkovStepVariance_eq_centered_square K hrow]
  exact Finset.sum_nonneg (fun y _ => mul_nonneg (hK x y) (sq_nonneg _))

theorem finiteMarkovPoissonVariance_nonneg (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1) (μ : Measure E) (g : E → ℝ) :
    0≤finiteMarkovPoissonVariance K μ g := by
  unfold finiteMarkovPoissonVariance finiteMarkovMean
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (finiteMarkovStepVariance_nonneg K hK hrow g x) ENNReal.toReal_nonneg)

end ProSto.Markov
