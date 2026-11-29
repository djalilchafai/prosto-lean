import ProSto.Markov.SourceGamblerRuinWalk
import ProSto.Markov.SourceEntranceAbsorptionVectors
import ProSto.Markov.AbsorbingSingletonRecurrentClassSource

/-! The two communication classes of the absorbed wealth chain at
French Markov lines 1293–1295, and accessibility of arbitrarily high fortunes. -/

open MeasureTheory Set
open scoped ENNReal
namespace ProSto.Markov

private theorem ruin_leads_edge {p : ℝ≥0∞} {x y : ℕ} (hp : 0 < ruinWalkKernel p x y) :
    sourceKernelLeads (ruinWalkKernel p) x y :=
  ⟨1,by decide,by simpa only [countableKernelPower_one] using hp⟩

private theorem ruin_positive_communicates (p : ℝ≥0∞) (hp : 0 < p) (h1 : p < 1) (n : ℕ) :
    sourceKernelCommunicates (ruinWalkKernel p) 1 (n+1) := by
  induction n with
  | zero => exact sourceKernelCommunicates_refl _ _
  | succ n ih =>
    apply sourceKernelCommunicates_trans _ ih
    have hu := (ruinWalkKernel_entries p (n+1) (by omega)).2.1
    have hd := (ruinWalkKernel_entries p (n+2) (by omega)).2.2.1
    refine Or.inr ⟨ruin_leads_edge ?_,ruin_leads_edge ?_⟩
    · simpa only [hu] using hp
    · change 0 < ruinWalkKernel p (n+2) ((n+2)-1)
      rw [hd]
      exact tsub_pos_of_lt h1

/-- Zero is an absorbing recurrence class, and the positive natural numbers
are one transient class. Each positive starting state leads to zero. -/
theorem ruin_walk_communication_classes (p : ℝ≥0∞) (hp : 0 < p) (h1 : p < 1) :
    let K := ruinWalkKernel p
    let row := ruinWalkKernel_row_sum p h1.le
    sourceKernelClassClosed K row {0} ∧ sourceIsRecurrenceClass K row {0} ∧
      sourceIsTransientClass K row {x : ℕ | 0 < x} ∧
      (∀ x y : ℕ, 0 < x → 0 < y → sourceKernelCommunicates K x y) ∧
      ∀ x : ℕ, 0 < x → sourceKernelLeads K x 0 := by
  let K := ruinWalkKernel p
  let row := ruinWalkKernel_row_sum p h1.le
  have hc0 : sourceKernelClassClosed K row {0} := (absorbingState_iff_diagonal_one K row 0).2 rfl
  obtain ⟨hr0,hcl0⟩ := canonical_absorbing_singleton_recurrentClass_source K row 0 hc0
  have hrec := (source_recurrenceClass_criterion_and_closed K row {0}).1.mpr ⟨0,hr0,hcl0⟩
  have hc (x : ℕ) (hx : 0 < x) : sourceKernelCommunicates K 1 x := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
    exact ruin_positive_communicates p hp h1 k
  have hclass : sourceCommunicationClass K 1 = {x : ℕ | 0 < x} := by
    ext y
    constructor
    · intro hy
      by_contra h
      have hy0 : y = 0 := by change ¬ 0 < y at h; omega
      subst y
      have hmem : 1 ∈ sourceCommunicationClass K 0 := sourceKernelCommunicates_symm K hy
      rw [hcl0] at hmem
      exact (by decide : 1 ∉ ({0} : Set ℕ)) hmem
    · exact hc y
  have hC : {x : ℕ | 0 < x} ∈ sourceIrreducibleClasses K := ⟨1,hclass⟩
  have h10 : 0 < K 1 0 := by
    rw [show K 1 0 = 1-p from (ruinWalkKernel_entries p 1 (by decide)).2.2.1]
    exact tsub_pos_of_lt h1
  have ht : sourceIsTransientClass K row {x : ℕ | 0 < x} := by
    rcases (source_irreducibleClass_homogeneous K row hC).1 with hr | ht
    · have hclosed := (source_recurrenceClass_criterion_and_closed K row _).2 hr
      exact (h10.ne' ((closedSet_iff_no_exit_edge K row _).1 hclosed 1 (by decide) 0 (by decide))).elim
    · exact ht
  refine ⟨hc0,hrec,ht, fun x y hx hy => sourceKernelCommunicates_trans K
    (sourceKernelCommunicates_symm K (hc x hx)) (hc y hy),fun x hx => ?_⟩
  have h := ruin_leads_edge h10
  rcases hc x hx with he | ⟨_,hback⟩
  · exact he ▸ h
  · exact sourceKernelLeads_trans K hback h

/-- With positive initial wealth, every higher target can be observed with
positive probability under the canonical point-start law. -/
theorem ruin_walk_arbitrarily_high (p : ℝ≥0∞) (hp : 0 < p) (h1 : p < 1)
    (x y : ℕ) (hx : 0 < x) (hy : x < y) :
    ∃ n : ℕ, 0 < (canonicalSourceLawFrom (ruinWalkKernel p) (ruinWalkKernel_row_sum p h1.le) x).measure
      {w | w n = y} := by
  rcases (ruin_walk_communication_classes p hp h1).2.2.2.1 x y hx (hx.trans hy) with eq | ⟨h,_⟩
  · exact (hy.ne eq).elim
  · obtain ⟨n,_,hn⟩ := h
    exact ⟨n,by rw [canonicalSourceLawFrom_marginal]; exact hn⟩

end ProSto.Markov
