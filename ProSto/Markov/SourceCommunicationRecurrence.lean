import ProSto.Markov.SourceCommunicationRelation
import ProSto.Markov.IrreducibleRecurrenceClassification
import ProSto.Markov.CanonicalMarkovGHSource

/-! Recurrence and transience are class properties, on the genuine canonical
chain of an arbitrary stochastic kernel. No irreducibility premise is used. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Literal source recurrence, from the actual positive first return. -/
def sourceStateRecurrent (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1) (x : E) : Prop :=
  canonicalReturnProbability K hK x x=1

/-- Literal source transience. -/
def sourceStateTransient (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1) (x : E) : Prop :=
  canonicalReturnProbability K hK x x<1

/-- This definition is exactly AE existence of a strictly positive return. -/
theorem sourceStateRecurrent_iff_actual_return (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) :
    sourceStateRecurrent K hK x ↔
      ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,∃ n : ℕ,0<n ∧ ω n=x :=
  (canonical_recurrentAt_iff_returnProbability_eq_one K hK x).symm

/-- Including the time-zero Green term does not change the recurrence test. -/
theorem sourceStateRecurrent_iff_green (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) :
    sourceStateRecurrent K hK x ↔ kernelGreenPotential K x x=⊤ := by
  have hsplit : kernelGreenPotential K x x=1+kernelGreenPotentialStar K x x := by
    change (∑' n,countableKernelPower K n x x)=_
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp only [countableKernelPower]
    rfl
  rw [hsplit,ENNReal.add_eq_top]
  simpa only [ENNReal.one_ne_top,false_or,sourceStateRecurrent] using (canonical_markovGH_source_theorem K hK).2.2.2.1 x

theorem sourceStateTransient_iff_not_recurrent (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) :
    sourceStateTransient K hK x ↔ ¬sourceStateRecurrent K hK x := by
  constructor
  · intro h he
    change canonicalReturnProbability K hK x x<1 at h
    rw [he] at h
    exact (lt_irrefl _ h)
  · intro h
    exact lt_of_le_of_ne (canonicalReturnProbability_le_one K hK x x) h

/-- The original transient Green criterion, with finite time-zero term. -/
theorem sourceStateTransient_iff_green (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) :
    sourceStateTransient K hK x ↔ kernelGreenPotential K x x<⊤ := by
  rw [sourceStateTransient_iff_not_recurrent,sourceStateRecurrent_iff_green,lt_top_iff_ne_top]

/-- A recurrent state cannot lead to a transient state: the source Green
factorization at the transient target bounds incoming visits, contradicting
infinitely many diagonal visits followed by the fixed positive path. -/
theorem sourceStateRecurrent_of_leads (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) {x y : E}
    (hx : sourceStateRecurrent K hK x) (hxy : sourceKernelLeads K x y) :
    sourceStateRecurrent K hK y := by
  by_contra hy
  have hyt := (sourceStateTransient_iff_not_recurrent K hK y).mpr hy
  have hfinite := canonicalGreen_incoming_finite_of_returnProbability_lt_one K hK y hyt x
  obtain ⟨n,_,hn⟩ := hxy
  have hdiag := kernelGreenPotential_diag_finite_of_entry_finite_of_accessible K x y hfinite ⟨n,hn⟩
  exact hdiag ((sourceStateRecurrent_iff_green K hK x).mp hx)

/-- The source nature is constant on the literal communication class. -/
theorem sourceStateRecurrent_iff_communicates (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) {x y : E} (hxy : sourceKernelCommunicates K x y) :
    sourceStateRecurrent K hK x ↔ sourceStateRecurrent K hK y := by
  rcases hxy with rfl|⟨hxy,hyx⟩
  · rfl
  · exact ⟨fun hx => sourceStateRecurrent_of_leads K hK hx hxy,
      fun hy => sourceStateRecurrent_of_leads K hK hy hyx⟩

theorem sourceStateTransient_iff_communicates (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) {x y : E} (hxy : sourceKernelCommunicates K x y) :
    sourceStateTransient K hK x ↔ sourceStateTransient K hK y := by
  rw [sourceStateTransient_iff_not_recurrent,sourceStateTransient_iff_not_recurrent,
    sourceStateRecurrent_iff_communicates K hK hxy]

end ProSto.Markov
