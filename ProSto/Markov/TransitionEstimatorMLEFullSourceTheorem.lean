import ProSto.Markov.TransitionEstimatorMLELogLikelihood
import ProSto.Markov.TransitionEstimatorMLEKernelCoordinates
import ProSto.Markov.TransitionEstimatorMLESourceConsistency

/-! Explicitly labelled completion of the finite-path MLE assertion,
ch-markov.tex:2866–2876. The raw-ratio counterexample is retained separately:
unvisited rows must be completed to stochastic rows. The companion maximizes
the actual likelihood/log-likelihood on the full countable kernel domain,
whose convexity and finite-state compactness are proved. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators
noncomputable section
namespace ProSto.Markov

theorem transitionMLE_completed_source_companion
    {E : Type*} [Countable E] [DecidableEq E]
    (ν : E → ℝ≥0∞) (η : ℕ → E) (n : ℕ) :
    (∀ x, ∑' y, transitionMLECompletedKernel η n x y = 1) ∧
    (fun x y => (transitionMLECompletedKernel η n x y).toReal) ∈ transitionMLERealKernels E ∧
    Convex ℝ (transitionMLERealKernels E) ∧
    (∀ _hE : Fintype E, IsCompact (transitionMLERealKernels E)) ∧
    (∀ Q : E → E → ℝ≥0∞, (∀ x, ∑' y, Q x y = 1) →
      ENNReal.log (transitionMLEPathLikelihood ν Q η n) =
        ENNReal.log (ν (η 0)) + ∑ k ∈ Finset.range n, ENNReal.log (Q (η k) (η (k+1))) ∧
      transitionMLEPathLikelihood ν Q η n ≤
        transitionMLEPathLikelihood ν (transitionMLECompletedKernel η n) η n ∧
      ENNReal.log (transitionMLEPathLikelihood ν Q η n) ≤
        ENNReal.log (transitionMLEPathLikelihood ν (transitionMLECompletedKernel η n) η n)) := by
  refine ⟨transitionMLECompletedKernel_row_sum η n,
    transitionMLE_kernel_real_coordinates _ (transitionMLECompletedKernel_row_sum η n),
    transitionMLERealKernels_convex E,
    ?_, fun Q hQ => ⟨transitionMLE_log_likelihood_decomposition ν Q η n,
      transitionMLE_full_likelihood_maximal ν η n Q hQ,
      transitionMLE_log_likelihood_maximal ν η n Q hQ⟩⟩
  intro hE
  letI := hE
  exact transitionMLERealKernels_compact E

theorem transitionMLE_candidate_prefix_probability
    {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (Q : E → E → ℝ≥0∞) (hQ : ∀ x, ∑' y, Q x y = 1) (η : ℕ → E) (n : ℕ) :
    (sourceMarkovProcess_from_initial_kernel ν hν Q hQ).measure
      {ζ : ℕ → E | ∀ i : Fin (n+1), ζ i.val = η i.val} =
      transitionMLEPathLikelihood ν Q η n := by
  let S := sourceMarkovProcess_from_initial_kernel ν hν Q hQ
  have h := sourceMarkovProcess_prefix_probability S n (fun i => η i.val)
  change S.measure {ζ : ℕ → E | ∀ i : Fin (n+1), ζ i.val = η i.val} =
    ν (η 0) * ∏ i : Fin n, Q (η i.val) (η (i.val+1)) at h
  change S.measure {ζ : ℕ → E | ∀ i : Fin (n+1), ζ i.val = η i.val} =
    ν (η 0) * ∏ k ∈ Finset.range n, Q (η k) (η (k+1))
  rw [h]
  exact congrArg (fun z => ν (η 0) * z)
    (Fin.prod_univ_eq_prod_range (fun k => Q (η k) (η (k+1))) n)

/-- Original observed sample, with each competing kernel interpreted through
its genuine canonical Markov process, not a supplied likelihood contract. -/
theorem transitionMLE_original_sample_maximizer
    {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E]
    (S : SourceMarkovProcess Ω E) (ω : Ω) (n : ℕ)
    (Q : E → E → ℝ≥0∞) (hQ : ∀ x, ∑' y, Q x y = 1) :
    (sourceMarkovProcess_from_initial_kernel S.initialLaw S.initialLaw_sum Q hQ).measure
      {ζ : ℕ → E | ∀ i : Fin (n+1), ζ i.val = S.trajectory ω i.val} ≤
    (sourceMarkovProcess_from_initial_kernel S.initialLaw S.initialLaw_sum
      (transitionMLECompletedKernel (S.trajectory ω) n)
        (transitionMLECompletedKernel_row_sum (S.trajectory ω) n)).measure
      {ζ : ℕ → E | ∀ i : Fin (n+1), ζ i.val = S.trajectory ω i.val} := by
  rw [transitionMLE_candidate_prefix_probability, transitionMLE_candidate_prefix_probability]
  exact transitionMLE_full_likelihood_maximal S.initialLaw (S.trajectory ω) n Q hQ

end ProSto.Markov
