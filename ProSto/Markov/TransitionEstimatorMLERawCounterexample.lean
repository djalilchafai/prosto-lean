import ProSto.Markov.TransitionEstimatorMLECounts
import ProSto.Markov.EstimPFullSourceTheorem
import ProSto.Markov.FiniteAndIidPositiveRecurrence
import ProSto.Markov.SourceMarkovProcessLawTransfer

/-! Literal finite-horizon boundary in the MLE prose: an unvisited row of
the printed ratio is zero, so the raw matrix need not be a transition kernel.
On an infinite state space this happens on every finite observed path. An
actual irreducible positive-recurrent source process witnesses all hypotheses;
the already accepted almost-sure consistency theorem is not refuted. -/
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace ProSto.Markov

theorem transitionMLERowCount_eq_source
    {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]
    (η : ℕ → E) (n : ℕ) (x : E) :
    transitionMLERowCount η n x = singletonVisitCount x η n := by
  rw [transitionMLERowCount, transitionMLERowIndices, Finset.card_eq_sum_ones, Finset.sum_filter]
  rfl

theorem transitionMLE_raw_Nat_not_stochastic (η : ℕ → ℕ) (n : ℕ) :
    ¬ ∀ x : ℕ, (∑' y, ENNReal.ofReal (transitionKernelEstimator x y η n)) = 1 := by
  let x := (∑ k ∈ Finset.range n, η k) + 1
  have hne (k : ℕ) (hk : k < n) : η k ≠ x := by
    have hh : η k ≤ ∑ j ∈ Finset.range n, η j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (η j)) (Finset.mem_range.mpr hk)
    dsimp [x]
    omega
  have hz : transitionMLERowCount η n x = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨hk,hη⟩ := Finset.mem_filter.mp hk
    exact hne k (Finset.mem_range.mp hk) hη
  have he (y : ℕ) : transitionKernelEstimator x y η n = 0 := by
    unfold transitionKernelEstimator
    rw [← transitionMLERowCount_eq_source, hz]
    simp
  intro hrows
  have hbad := hrows x
  simp only [he, ENNReal.ofReal_zero, tsum_zero] at hbad
  exact zero_ne_one hbad

theorem transitionMLE_raw_source_counterexample :
    ∃ S : SourceMarkovProcess (ℕ → ℕ) ℕ,
      (∀ u v : ℕ, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower S.transition n u v) ∧
      (∀ x, canonicalMeanReturnTime S.transition S.transition_row_sum x < ⊤) ∧
      InvariantENNWeight S.transition geometricIidMass ∧
      (∑' x, geometricIidMass x) = 1 ∧
      (∀ ω n, ¬ ∀ x : ℕ,
        (∑' y, ENNReal.ofReal (transitionKernelEstimator x y (S.trajectory ω) n)) = 1) := by
  let K := iidProbabilityKernel geometricIidMass
  let hK := iidProbabilityKernel_row_sum geometricIidMass geometricIidMass_sum
  let S := sourceMarkovProcess_from_initial_kernel geometricIidMass geometricIidMass_sum K hK
  refine ⟨S, iidProbabilityKernel_irreducible geometricIidMass geometricIidMass_pos,
    ?_, iidProbabilityKernel_invariant geometricIidMass geometricIidMass_sum,
    geometricIidMass_sum, fun ω n => transitionMLE_raw_Nat_not_stochastic (S.trajectory ω) n⟩
  intro x
  exact (geometricIid_infinite_positiveRecurrent.2.2.1 x).1

end ProSto.Markov
