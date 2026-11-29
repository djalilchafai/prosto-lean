import ProSto.Markov.SourceCommunicationRecurrence
import ProSto.Markov.SuccessiveReturnMarkovFromFirstHit

/-! A recurrent state and any state reachable from it must communicate.
The return path is derived from actual infinite-return events and first-hit
strong Markov, rather than inferred merely from recurrence of both states. -/
open MeasureTheory Set Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- Actual strictly positive-hit probability is positive exactly on source
positive-time reachability, including diagonal states with no return. -/
theorem canonicalReturnProbability_pos_iff_leads (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x y : E) :
    0<canonicalReturnProbability K hK x y ↔ sourceKernelLeads K x y := by
  let P := (canonicalSourceLawFrom K hK x).measure
  have he : firstHitAtYEvent (actualFirstReturn y) y =
      ⋃ n : ℕ,{ω : ℕ → E | ω (n+1)=y} := by
    rw [actualFirstHitEvent_eq_positiveVisit]
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨n,hn,hy⟩
      exact ⟨n-1,by simpa [Nat.sub_add_cancel (by omega : 1≤n)] using hy⟩
    · rintro ⟨n,hn⟩
      exact ⟨n+1,by omega,hn⟩
  change 0<P (firstHitAtYEvent (actualFirstReturn y) y) ↔ _
  rw [he]
  constructor
  · intro hp
    by_contra hnone
    have hz (n : ℕ) : P {ω | ω (n+1)=y}=0 := by
      rw [canonicalSourceLawFrom_marginal K hK]
      exact le_antisymm (le_of_not_gt (fun hn => hnone ⟨n+1,by omega,hn⟩)) bot_le
    rw [measure_iUnion_null hz] at hp
    exact (lt_irrefl _ hp)
  · rintro ⟨n,hn,hxy⟩
    have hsub : {ω : ℕ → E | ω n=y} ⊆ ⋃ k : ℕ,{ω : ℕ → E | ω (k+1)=y} := by
      intro ω hω
      exact Set.mem_iUnion.mpr ⟨n-1,by simpa [Nat.sub_add_cancel (by omega : 1≤n)] using hω⟩
    have hatom : 0<P {ω | ω n=y} := by
      simpa only [P,canonicalSourceLawFrom_marginal K hK] using hxy
    exact hatom.trans_le (measure_mono hsub)

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] in
/-- Deleting any finite prefix preserves infinitely many visits, pathwise. -/
theorem sourceInfiniteVisits_shift_iff (x : E) (n : ℕ) (ω : ℕ → E) :
    (fun k => ω (n+k))∈pathInfiniteVisitsSet x ↔ ω∈pathInfiniteVisitsSet x := by
  induction n with
  | zero => simp only [Nat.zero_add]
  | succ n ih =>
    have hstep := pathVisitCount_infinite_iff_afterZero x (fun k => ω (n+k))
    change pathVisitCount x (fun k => ω ((n+1)+k))=⊤ ↔ pathVisitCount x ω=⊤
    change pathVisitCount x (fun k => ω (n+k))=⊤ ↔ pathVisitCount x ω=⊤ at ih
    rw [← ih]
    simpa only [pathVisitCountAfterZero,pathVisitCount,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using hstep.symm

/-- The derived successive-return strong Markov calculation gives the
probability-one event of actual infinitely many returns at a recurrent state. -/
theorem sourceStateRecurrent_infiniteVisits_ae (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) (hx : sourceStateRecurrent K hK x) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,ω∈pathInfiniteVisitsSet x := by
  let P := fun z => (canonicalSourceLawFrom K hK z).measure
  let := (canonicalSourceLawFrom K hK x).probability
  have hReturn := successiveReturnMarkovContract_of_strongMarkovAtFirstHit P actualFirstReturn
    actualFirstReturn_isFirstHitFamily (canonicalSourceLawFrom_strongMarkovAtActualFirstHit K hK) x
  have hp := probability_infiniteReturns_eq_one_of_rho_eq_one P actualFirstReturn x
    (canonicalSourceLawFrom K hK x).probability hReturn hx
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff (pathInfiniteVisitsSet_measurable x)).mpr hp

/-- First-hit strong Markov shows that every state reachable from recurrent x
almost surely sees infinitely many subsequent x visits, hence actually hits x. -/
theorem sourceStateRecurrent_reachable_hits_back (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) {x y : E}
    (hx : sourceStateRecurrent K hK x) (hxy : sourceKernelLeads K x y) :
    canonicalReturnProbability K hK y x=1 := by
  let P := fun z => (canonicalSourceLawFrom K hK z).measure
  let := (canonicalSourceLawFrom K hK y).probability
  have hinf := sourceStateRecurrent_infiniteVisits_ae K hK x hx
  have hρ : 0<canonicalReturnProbability K hK x y :=
    (canonicalReturnProbability_pos_iff_leads K hK x y).mpr hxy
  have hStrong := canonicalSourceLawFrom_strongMarkovAtActualFirstHit K hK x y
    (pathInfiniteVisitsIndicator x) (pathInfiniteVisitsIndicator_measurable x).aemeasurable
  have hae : (fun ω : ℕ → E => if (actualFirstReturn y ω).isSome then
      pathInfiniteVisitsIndicator x (pathShiftAtFirstHit (actualFirstReturn y) ω) else 0)
      =ᵐ[P x] (firstHitAtYEvent (actualFirstReturn y) y).indicator (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [hinf] with ω hω
    have hshift : pathVisitCount x (pathShiftAtFirstHit (actualFirstReturn y) ω)=⊤ := by
      cases ht : actualFirstReturn y ω with
      | none =>
        have hpath : pathShiftAtFirstHit (actualFirstReturn y) ω=ω := by
          funext k
          simp [pathShiftAtFirstHit,ht]
        rw [hpath]
        exact hω
      | some t =>
        have hh := (sourceInfiniteVisits_shift_iff x t ω).mpr hω
        change pathVisitCount x (fun k => ω (t+k))=⊤ at hh
        have hpath : pathShiftAtFirstHit (actualFirstReturn y) ω=(fun k => ω (t+k)) := by
          funext k
          simp [pathShiftAtFirstHit,ht]
        rw [hpath]
        exact hh
    have hhit : ω∈firstHitAtYEvent (actualFirstReturn y) y ↔ (actualFirstReturn y ω).isSome := by
      rw [← firstHitIsSome_eq_firstHitAtYEvent _ y (actualFirstReturn_isFirstHitFamily y)]
      rfl
    simp [pathInfiniteVisitsIndicator,hshift,Set.indicator,hhit]
  rw [lintegral_congr_ae hae,lintegral_indicator
    (firstHitAtYEvent_measurable actualFirstReturn y actualFirstReturn_isFirstHitFamily)] at hStrong
  simp only [lintegral_const,one_mul,Measure.restrict_apply_univ] at hStrong
  rw [lintegral_pathInfiniteVisitsIndicator] at hStrong
  have hhit : P x {ω | (actualFirstReturn y ω).isSome}=canonicalReturnProbability K hK x y := by
    rw [firstHitIsSome_eq_firstHitAtYEvent _ y (actualFirstReturn_isFirstHitFamily y)]
    rfl
  rw [hhit] at hStrong
  change canonicalReturnProbability K hK x y =
    canonicalReturnProbability K hK x y*P y (pathInfiniteVisitsSet x) at hStrong
  have he := congrArg (fun a : ℝ≥0∞ => (canonicalReturnProbability K hK x y)⁻¹*a) hStrong
  have hfinite : canonicalReturnProbability K hK x y≠⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (canonicalReturnProbability_le_one K hK x y)
  rw [ENNReal.inv_mul_cancel (ne_of_gt hρ) hfinite,← mul_assoc,
    ENNReal.inv_mul_cancel (ne_of_gt hρ) hfinite,one_mul] at he
  have hsub : pathInfiniteVisitsSet x ⊆ firstHitAtYEvent (actualFirstReturn x) x := by
    intro ω hω
    have hsome := ((pathInfiniteVisits_iff_firstHit_shift (actualFirstReturn x) x
      (actualFirstReturn_isFirstHitFamily x) ω).mp hω).1
    rw [← firstHitIsSome_eq_firstHitAtYEvent _ x (actualFirstReturn_isFirstHitFamily x)]
    exact hsome
  apply le_antisymm (canonicalReturnProbability_le_one K hK y x)
  calc
    1=P y (pathInfiniteVisitsSet x) := he
    _ ≤ canonicalReturnProbability K hK y x := measure_mono hsub

end ProSto.Markov
