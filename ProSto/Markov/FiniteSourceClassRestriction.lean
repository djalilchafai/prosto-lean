import ProSto.Markov.CommunicationClassesFullSourceTheorem
import ProSto.Markov.FiniteAndIidPositiveRecurrence

/-! Restricting the actual kernel to a closed recurrent communication class
produces a stochastic irreducible kernel. Singleton classes require an actual
positive return, not a false reflexive positive-time reachability convention. -/
open MeasureTheory Set Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

def sourceRestrictedKernel (K : E → E → ℝ≥0∞) (C : Set E) : C → C → ℝ≥0∞ :=
  fun x y => K x y

/-- Outgoing support of a recurrent class is derived from its actual
strong-Markov back-accessibility theorem. -/
theorem sourceRecurrentClass_row_support (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) (hx : sourceStateRecurrent K hK x)
    (u : E) (hu : u∈sourceCommunicationClass K x) (v : E)
    (hv : v∉sourceCommunicationClass K x) : K u v=0 := by
  by_contra hn
  have hp : 0<countableKernelPower K 1 u v := by
    simpa [countableKernelPower,countableKernelComp,ite_mul] using pos_iff_ne_zero.mpr hn
  exact hv (sourceRecurrentClass_power_stays K hK x hx u hu 1 v hp)

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- A source closed support condition propagates through every actual power. -/
theorem sourceKernel_power_zero_outside (K : E → E → ℝ≥0∞) (C : Set E)
    (hclosed : ∀ u∈C,∀ v,v∉C → K u v=0) (u : E) (hu : u∈C) (n : ℕ) :
    ∀ v,v∉C → countableKernelPower K n u v=0 := by
  induction n with
  | zero =>
    intro v hv
    have hne : u≠v := fun h => hv (h ▸ hu)
    simp [countableKernelPower,hne]
  | succ n ih =>
    intro v hv
    change (∑' z,countableKernelPower K n u z*K z v)=0
    apply ENNReal.tsum_eq_zero.mpr
    intro z
    by_cases hz : z∈C
    · simp [hclosed z hz v hv]
    · simp [ih z hz]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Restriction keeps the genuine ambient powers; intermediate states outside
C contribute zero rather than being assumed absent from every path. -/
theorem sourceRestrictedKernel_power (K : E → E → ℝ≥0∞) (C : Set E)
    (hclosed : ∀ u∈C,∀ v,v∉C → K u v=0) (n : ℕ) (u v : C) :
    countableKernelPower (sourceRestrictedKernel K C) n u v=countableKernelPower K n u v := by
  induction n generalizing u v with
  | zero => simp [countableKernelPower,Subtype.ext_iff]
  | succ n ih =>
    change (∑' z : C,countableKernelPower (sourceRestrictedKernel K C) n u z*K z v)=
      ∑' z : E,countableKernelPower K n u z*K z v
    simp_rw [ih]
    apply tsum_subtype_eq_of_support_subset (s:=C)
      (f:=fun z : E => countableKernelPower K n u z*K z v)
    intro z hz
    by_contra hn
    have hzero := sourceKernel_power_zero_outside K C hclosed u u.prop n z hn
    exact hz (by simp [hzero])

/-- Recurrent classes really carry stochastic restricted rows. -/
theorem sourceRecurrentClass_restricted_row_sum (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) (hx : sourceStateRecurrent K hK x)
    (u : sourceCommunicationClass K x) :
    (∑' v,sourceRestrictedKernel K (sourceCommunicationClass K x) u v)=1 := by
  change (∑' v : sourceCommunicationClass K x,K u v)=1
  rw [tsum_subtype_eq_of_support_subset]
  · exact hK u
  · intro v hv
    by_contra hn
    exact hv (sourceRecurrentClass_row_support K hK x hx u u.prop v hn)

/-- Actual irreducibility of the restricted class, including a recurrent
singleton with no one-step loop. -/
theorem sourceRecurrentClass_restricted_irreducible (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) (hx : sourceStateRecurrent K hK x) :
    ∀ u v : sourceCommunicationClass K x,∃ n : ℕ,0<n ∧
      0<countableKernelPower (sourceRestrictedKernel K (sourceCommunicationClass K x)) n u v := by
  intro u v
  have hcomm : sourceKernelCommunicates K u v := sourceKernelCommunicates_trans K
    (sourceKernelCommunicates_symm K u.prop) v.prop
  have hlead : sourceKernelLeads K u v := by
    by_cases huv : u=v
    · subst v
      have hu := (sourceStateRecurrent_iff_communicates K hK u.prop).mp hx
      apply (canonicalReturnProbability_pos_iff_leads K hK u u).mp
      rw [hu]
      exact zero_lt_one
    · exact (hcomm.resolve_left (fun h => huv (Subtype.ext h))).1
  obtain ⟨n,hn,hp⟩ := hlead
  refine ⟨n,hn,?_⟩
  rw [sourceRestrictedKernel_power K _ (sourceRecurrentClass_row_support K hK x hx) n]
  exact hp

/-- The source finite irreducible theorem now applies to each literal closed
class, not to the possibly reducible ambient chain. -/
theorem finite_source_class_unique_probability [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) (hx : sourceStateRecurrent K hK x) :
    ∃! π : sourceCommunicationClass K x → ℝ≥0∞,
      InvariantENNWeight (sourceRestrictedKernel K (sourceCommunicationClass K x)) π ∧
        (∑' y,π y)=1 := by
  let hrow := sourceRecurrentClass_restricted_row_sum K hK x hx
  let hirr := sourceRecurrentClass_restricted_irreducible K hK x hx
  exact (finite_irreducible_positiveRecurrent _ hrow hirr
    ⟨x,sourceCommunicationClass_self K x⟩).2.2

end ProSto.Markov
