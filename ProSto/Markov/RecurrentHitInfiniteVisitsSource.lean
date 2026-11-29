import ProSto.Markov.SourceRecurrentReachability
import ProSto.Markov.SourceMarkovGHOriginalSpace

/-! Table cell ch-markov.tex:844. For recurrent target x and every starting
state y, rho(y,x)=P^y(N_x=infinity), including unreachable starting states.
The positive-hit factorization is instantiated on the actual canonical chain;
no marginal, first-hit or strong-Markov contract is a caller premise. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- A recurrent target's actual positive-hit probability equals its infinite
visit probability from every starting state. No positive-accessibility or
irreducibility premise is needed. -/
theorem canonical_recurrent_hit_eq_infiniteVisits_source
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w=1) (x y : E)
    (hx : canonicalReturnProbability K hK x x=1) :
    canonicalReturnProbability K hK y x =
      (canonicalSourceLawFrom K hK y).measure (pathInfiniteVisitsSet x) := by
  have hself := sourceStateRecurrent_infiniteVisits_ae K hK x hx
  have hone : (canonicalSourceLawFrom K hK x).measure (pathInfiniteVisitsSet x) = 1 := by
    letI := (canonicalSourceLawFrom K hK x).probability
    apply (prob_compl_eq_zero_iff (pathInfiniteVisitsSet_measurable x)).mp
    exact (ae_iff).mp hself
  have hfactor := (canonical_markovGH_source_theorem K hK).1 y x
  rw [hone, mul_one] at hfactor
  exact hfactor.symm

/-- Literal original-space table statement for the primitive source chain
started at y. Both sides are actual events of its given trajectory: a
strictly-positive hit and infinitely many total visits. -/
theorem sourceMarkov_recurrent_hit_eq_infiniteVisits_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) (x y : E)
    (hstart : S.initialLaw = fun z => if z=y then 1 else 0)
    (hx : canonicalReturnProbability S.transition S.transition_row_sum x x=1) :
    S.measure {ω | ∃ n : ℕ, 0<n ∧ S.trajectory ω n=x} =
      S.measure {ω | pathVisitCount x (S.trajectory ω)=∞} := by
  have hp := sourceMarkov_positiveHit_probability S S.transition S.transition_row_sum y hstart rfl x
  have hi := sourceMarkov_infiniteVisits_probability S S.transition S.transition_row_sum y hstart rfl x
  change S.measure {ω | ∃ n : ℕ, 0<n ∧ S.trajectory ω n=x} = _ at hp
  change S.measure {ω | pathVisitCount x (S.trajectory ω)=∞} = _ at hi
  rw [hp, hi]
  exact canonical_recurrent_hit_eq_infiniteVisits_source S.transition S.transition_row_sum x y hx

end ProSto.Markov
