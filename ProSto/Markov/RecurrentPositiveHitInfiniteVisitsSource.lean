import ProSto.Markov.SourceRecurrentReachability
import ProSto.Markov.SourceMarkovGHOriginalSpace

/-! Exact left table cell ch-markov.tex:842: if x is recurrent and
rho(x,y)>0, then P^x(N_y=infinity)=1. Recurrence is assumed at the starting
state x; recurrence at the target y and probability-one hitting are derived.
The original-space endpoint uses primitive source chains and actual events.
No neighboring cell or reciprocal formula is asserted. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- Positive-time reachability from a recurrent starting state forces actual
infinitely many visits to the target with probability one. Both states may
coincide. No target recurrence or irreducibility premise is needed. -/
theorem canonical_recurrent_positiveHit_infiniteVisits_source
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w=1) (x y : E)
    (hx : canonicalReturnProbability K hK x x=1)
    (hxy : 0 < canonicalReturnProbability K hK x y) :
    (canonicalSourceLawFrom K hK x).measure (pathInfiniteVisitsSet y)=1 := by
  have hxRec : sourceStateRecurrent K hK x := hx
  have hLeads := (canonicalReturnProbability_pos_iff_leads K hK x y).mp hxy
  have hyRec := sourceStateRecurrent_of_leads K hK hxRec hLeads
  have hBack := sourceStateRecurrent_reachable_hits_back K hK hxRec hLeads
  have hLeadsBack : sourceKernelLeads K y x :=
    (canonicalReturnProbability_pos_iff_leads K hK y x).mp (by rw [hBack]; norm_num)
  have hForward := sourceStateRecurrent_reachable_hits_back K hK hyRec hLeadsBack
  have hyAe := sourceStateRecurrent_infiniteVisits_ae K hK y hyRec
  rw [ae_iff] at hyAe
  letI := (canonicalSourceLawFrom K hK y).probability
  have hyProb : (canonicalSourceLawFrom K hK y).measure (pathInfiniteVisitsSet y)=1 :=
    (prob_compl_eq_zero_iff (pathInfiniteVisitsSet_measurable y)).mp hyAe
  rw [(canonical_markovGH_source_theorem K hK).1 x y, hForward, hyProb, mul_one]

/-- Exact source statement on an arbitrary original sample space under P^x.
The hypotheses are the actual positive self-return and positive-hit event
probabilities. The conclusion counts the actual coordinate visits from n=0. -/
theorem sourceMarkov_recurrent_positiveHit_infiniteVisits_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) (x y : E)
    (hstart : S.initialLaw = fun z => if z=x then 1 else 0)
    (hx : sourceMarkovPositiveHitProbability S x=1)
    (hxy : 0 < sourceMarkovPositiveHitProbability S y) :
    S.measure {ω | (∑' n : ℕ, if S.trajectory ω n=y then (1 : ℝ≥0∞) else 0)=∞}=1 := by
  have hpSelf := sourceMarkov_positiveHit_probability S S.transition S.transition_row_sum
    x hstart rfl x
  have hpTarget := sourceMarkov_positiveHit_probability S S.transition S.transition_row_sum
    x hstart rfl y
  have hc := canonical_recurrent_positiveHit_infiniteVisits_source
    S.transition S.transition_row_sum x y (by rwa [← hpSelf]) (by rwa [← hpTarget])
  change S.measure (S.trajectory ⁻¹' pathInfiniteVisitsSet y)=1
  rw [sourceMarkov_infiniteVisits_probability S S.transition S.transition_row_sum x hstart rfl y]
  exact hc

end ProSto.Markov
