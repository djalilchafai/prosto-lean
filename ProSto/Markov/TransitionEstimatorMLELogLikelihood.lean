import ProSto.Markov.TransitionEstimatorMLELikelihood

/-! The printed log-likelihood decomposition with the explicit usual
boundary convention log(0)=-∞. Maximization therefore includes all stochastic
competitors, even those assigning zero mass to an observed transition. -/
open scoped BigOperators ENNReal
noncomputable section
namespace ProSto.Markov

theorem transitionMLE_log_prod {I : Type*} (s : Finset I) (f : I → ℝ≥0∞) :
    ENNReal.log (∏ i ∈ s, f i) = ∑ i ∈ s, ENNReal.log (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi, ENNReal.log_mul_add, ih]

theorem transitionMLE_log_likelihood_decomposition
    {E : Type*} (ν : E → ℝ≥0∞) (Q : E → E → ℝ≥0∞) (η : ℕ → E) (n : ℕ) :
    ENNReal.log (transitionMLEPathLikelihood ν Q η n) =
      ENNReal.log (ν (η 0)) + ∑ k ∈ Finset.range n, ENNReal.log (Q (η k) (η (k+1))) := by
  rw [transitionMLEPathLikelihood, ENNReal.log_mul_add, transitionMLE_log_prod]

end ProSto.Markov
