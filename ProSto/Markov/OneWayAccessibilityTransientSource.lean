import ProSto.Markov.SourceRecurrentReachability
import ProSto.Markov.SourceMarkovGHOriginalSpace

/-! Exact second sentence of ch-markov.tex:870: if x leads to y and
not y to x, then x is transient. Accessibility means a strictly positive
kernel power at a strictly positive time. Actual positive-return probability
is used, both canonically and on the original sample space. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- One-way positive-time accessibility forces actual canonical transience.
No irreducibility or recurrence/transience classification is a caller input. -/
theorem canonical_oneWayAccessibility_transient_source
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w=1) (x y : E)
    (hxy : ∃ n : ℕ, 0<n ∧ 0<countableKernelPower K n x y)
    (hyx : ¬∃ n : ℕ, 0<n ∧ 0<countableKernelPower K n y x) :
    canonicalReturnProbability K hK x x<1 := by
  apply lt_of_le_of_ne (canonicalReturnProbability_le_one K hK x x)
  intro hx
  have hback := sourceStateRecurrent_reachable_hits_back K hK hx hxy
  apply hyx
  apply (canonicalReturnProbability_pos_iff_leads K hK y x).mp
  rw [hback]
  norm_num

/-- On any primitive source chain under P^x, the same literal kernel-power
conditions imply that its actual strictly-positive self-return event has
probability less than one. The trajectory law is derived, not assumed. -/
theorem sourceMarkov_oneWayAccessibility_transient_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) (x y : E)
    (hstart : S.initialLaw = fun z => if z=x then 1 else 0)
    (hxy : ∃ n : ℕ, 0<n ∧ 0<countableKernelPower S.transition n x y)
    (hyx : ¬∃ n : ℕ, 0<n ∧ 0<countableKernelPower S.transition n y x) :
    S.measure {ω | ∃ n : ℕ, 0<n ∧ S.trajectory ω n=x}<1 := by
  have hp := sourceMarkov_positiveHit_probability S S.transition S.transition_row_sum
    x hstart rfl x
  change S.measure {ω | ∃ n : ℕ, 0<n ∧ S.trajectory ω n=x} = _ at hp
  rw [hp]
  exact canonical_oneWayAccessibility_transient_source S.transition S.transition_row_sum x y hxy hyx

end ProSto.Markov
