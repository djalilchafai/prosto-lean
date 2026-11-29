import ProSto.Markov.SourceClosedClassReductions
import ProSto.Markov.OneWayAccessibilityTransientSource
import ProSto.Markov.AbsorbingSingletonRecurrentClassSource
import Mathlib.LinearAlgebra.Matrix.Notation
import ProSto.Markov.SourceSetVisitCounts
import ProSto.Markov.SourceReturnProbabilityPositivePassage

/-! The four-state classification example in `ch-markov.tex` lines 994–1011.
The source labels a, b, c and d are represented in their printed order by Fin 4. -/

open Set MeasureTheory
open scoped ENNReal
namespace ProSto.Markov

/-- The integer numerators in the source's matrix, with common denominator four. -/
def fourStateCounts : Matrix (Fin 4) (Fin 4) ℕ :=
  !![4, 0, 0, 0; 0, 2, 1, 1; 0, 0, 1, 3; 0, 0, 2, 2]

noncomputable def fourStateKernel (x y : Fin 4) : ℝ≥0∞ :=
  (((fourStateCounts x y : NNReal) / 4 : NNReal) : ℝ≥0∞)

/-- Each displayed row gives a probability distribution. -/
theorem fourStateKernel_row_sum (x : Fin 4) : ∑' y, fourStateKernel x y = 1 := by
  rw [tsum_fintype, Fin.sum_univ_four]
  unfold fourStateKernel
  fin_cases x <;> norm_cast <;> norm_num [fourStateCounts]

/-- The literal four-by-four matrix, including every off-diagonal zero. -/
theorem fourState_matrix_display :
    fourStateCounts = !![4, 0, 0, 0; 0, 2, 1, 1; 0, 0, 1, 3; 0, 0, 2, 2] ∧
    (∀ x y, fourStateKernel x y = (((fourStateCounts x y : NNReal) / 4 : NNReal) : ℝ≥0∞)) ∧
    ∀ x, ∑' y, fourStateKernel x y = 1 :=
  ⟨rfl, fun _ _ => rfl, fourStateKernel_row_sum⟩

theorem fourState_a_absorbing_recurrent :
    sourceKernelClassClosed fourStateKernel fourStateKernel_row_sum {0} ∧
    sourceStateRecurrent fourStateKernel fourStateKernel_row_sum 0 := by
  have hz := (absorbingState_iff_diagonal_one _ fourStateKernel_row_sum 0).mpr
    (by norm_num [fourStateKernel, fourStateCounts])
  exact ⟨hz, (canonical_absorbing_singleton_recurrentClass_source _ _ 0 hz).1⟩

private theorem fourState_leads_of_edge {x y : Fin 4} (h : 0 < fourStateKernel x y) :
    sourceKernelLeads fourStateKernel x y :=
  ⟨1, Nat.zero_lt_one, (countableKernelPower_one fourStateKernel x y).symm ▸ h⟩

theorem fourState_b_transient :
    sourceKernelLeads fourStateKernel 1 2 ∧
    (∀ x : Fin 4, x ≠ 1 → ¬sourceKernelLeads fourStateKernel x 1) ∧
    sourceStateTransient fourStateKernel fourStateKernel_row_sum 1 := by
  have edge : sourceKernelLeads fourStateKernel 1 2 :=
    fourState_leads_of_edge (by norm_num [fourStateKernel, fourStateCounts])
  have noback (x : Fin 4) (hx : x ≠ 1) : ¬sourceKernelLeads fourStateKernel x 1 := by
    rintro ⟨n, _, hp⟩
    let C : Set (Fin 4) := {z | z ≠ 1}
    have out (u : Fin 4) (hu : u ∈ C) (v : Fin 4) (hv : v ∉ C) : fourStateKernel u v = 0 := by
      have he : v = 1 := by simpa [C] using hv
      subst v
      fin_cases u <;> norm_num [C, fourStateKernel, fourStateCounts] at *
    exact hp.ne' (sourceKernel_power_zero_outside fourStateKernel C out x hx n 1 (by simp [C]))
  exact ⟨edge, noback, canonical_oneWayAccessibility_transient_source _ _ 1 2 edge (noback 2 (by decide))⟩

theorem fourState_cd_closed :
    sourceKernelClassClosed fourStateKernel fourStateKernel_row_sum {2,3} := by
  apply (closedSet_iff_no_exit_edge _ _ _).mpr
  intro u hu v hv
  simp only [mem_insert_iff, mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> fin_cases v <;> norm_num [fourStateKernel, fourStateCounts] at *

private theorem fourState_class_c :
    sourceCommunicationClass fourStateKernel 2 = {2,3} := by
  have cd : sourceKernelCommunicates fourStateKernel 2 3 :=
    Or.inr ⟨fourState_leads_of_edge (by norm_num [fourStateKernel, fourStateCounts]),
      fourState_leads_of_edge (by norm_num [fourStateKernel, fourStateCounts])⟩
  ext y
  constructor
  · rintro (rfl | ⟨⟨n, _, hp⟩, _⟩)
    · simp
    · by_contra hy
      exact hp.ne' (sourceKernel_power_zero_outside _ _ ((closedSet_iff_no_exit_edge _ _ _).mp fourState_cd_closed)
        2 (by simp) n y hy)
  · rintro (rfl | h)
    · exact sourceKernelCommunicates_refl _ _
    · have : y = 3 := h
      exact this ▸ cd

/-- These are exactly the three irreducible classes. -/
theorem fourState_communication_classes :
    sourceIrreducibleClasses fourStateKernel = {{0}, {2,3}, {1}} := by
  have ca := (canonical_absorbing_singleton_recurrentClass_source _ _ 0 fourState_a_absorbing_recurrent.1).2
  have cb : sourceCommunicationClass fourStateKernel 1 = {1} := by
    ext y
    constructor
    · rintro (rfl | ⟨_, back⟩)
      · rfl
      · by_contra hy
        exact fourState_b_transient.2.1 y hy back
    · rintro rfl
      exact sourceKernelCommunicates_refl _ _
  have cd : sourceKernelCommunicates fourStateKernel 2 3 := by
    change 3 ∈ sourceCommunicationClass fourStateKernel 2
    simp [fourState_class_c]
  have ce := (sourceCommunicationClass_eq_iff _ 2 3).mpr cd
  ext C
  constructor
  · rintro ⟨x, rfl⟩
    fin_cases x <;> simp [ca, cb, ← ce, fourState_class_c]
  · rintro (rfl | rfl | h)
    · exact ⟨0, ca⟩
    · exact ⟨2, fourState_class_c⟩
    · have : C = {1} := h
      exact ⟨1, cb.trans this.symm⟩

/-- The first two listed classes are both closed and recurrent. -/
theorem fourState_first_two_classes_closed_recurrent :
    (sourceKernelClassClosed fourStateKernel fourStateKernel_row_sum {0} ∧
      sourceIsRecurrenceClass fourStateKernel fourStateKernel_row_sum {0}) ∧
    (sourceKernelClassClosed fourStateKernel fourStateKernel_row_sum {2,3} ∧
      sourceIsRecurrenceClass fourStateKernel fourStateKernel_row_sum {2,3}) := by
  have ha := fourState_a_absorbing_recurrent
  have ca := (canonical_absorbing_singleton_recurrentClass_source _ _ 0 ha.1).2
  refine ⟨⟨ha.1, (source_recurrenceClass_criterion_and_closed _ _ _).1.mpr ⟨0, ha.2, ca⟩⟩,
    fourState_cd_closed, ?_⟩
  have hclass : ({2,3} : Set (Fin 4)) ∈ sourceIrreducibleClasses fourStateKernel := ⟨2, fourState_class_c⟩
  rcases (source_irreducibleClass_homogeneous _ fourStateKernel_row_sum hclass).1 with hr | ht
  · exact hr
  · obtain ⟨_, _, _, inf, _⟩ := closed_transient_class_reduces_to_case_two _ _ _ ht fourState_cd_closed
    exact ((not_finite_iff_infinite.mpr inf) inferInstance).elim

private theorem fourState_initial_ae (u : Fin 4) :
    ∀ᵐ w ∂(canonicalSourceLawFrom fourStateKernel fourStateKernel_row_sum u).measure, w 0 = u := by
  let L := canonicalSourceLawFrom fourStateKernel fourStateKernel_row_sum u
  let : IsProbabilityMeasure L.measure := L.probability
  change ∀ᵐ w ∂L.measure, w 0 = u
  apply (prob_compl_eq_zero_iff ((measurableSet_singleton u).preimage (measurable_pi_apply 0))).2
  change L.measure {w | w 0 = u} = 1
  simpa [L, countableKernelPower] using
    canonicalSourceLawFrom_marginal fourStateKernel fourStateKernel_row_sum u 0 u

/-- When the two states differ, the ordinary and positive hitting times agree
almost surely under the law started at the first state. -/
theorem fourState_crossing_time_eq (u v : Fin 4) (huv : u ≠ v) :
    ∀ᵐ w ∂(canonicalSourceLawFrom fourStateKernel fourStateKernel_row_sum u).measure,
      sourcePathFirstHit {v} w = actualPositiveHitTime v w := by
  filter_upwards [fourState_initial_ae u] with w init
  simpa [init, huv] using (setVisitCount_singleton w v).2.1

/-- In a closed two-state set, failure to hit the other state by time n
is exactly the constant prefix through n, up to a null set. -/
private theorem two_state_hit_tail (u v : Fin 4) (huv : u ≠ v)
    (hc : sourceKernelClassClosed fourStateKernel fourStateKernel_row_sum {u, v}) (n : ℕ) :
    (canonicalSourceLawFrom fourStateKernel fourStateKernel_row_sum u).measure
      {w | (n : WithTop ℕ) < actualPositiveHitTime v w} = (fourStateKernel u u)^n := by
  let L := canonicalSourceLawFrom fourStateKernel fourStateKernel_row_sum u
  have init := fourState_initial_ae u
  have stay := (sourceClosedSet_iff_canonical_absorbing_source _ _ _).mp hc u (by simp)
  have eqs : {w | (n : WithTop ℕ) < actualPositiveHitTime v w} =ᵐ[L.measure]
      pathHistoryCylinder n (fun _ => u) := by
    filter_upwards [init, stay] with w h0 hw
    apply propext
    change (n : WithTop ℕ) < actualPositiveHitTime v w ↔ ∀ i : Fin (n+1), w i.val = u
    rw [lt_iff_not_ge, actualPositiveHitTime_le_iff]
    constructor
    · intro avoid i
      rcases hw i with atU | atV
      · exact atU
      · by_cases hi : i.val = 0
        · simpa [hi] using h0
        · exact (avoid ⟨i.val, Nat.pos_of_ne_zero hi, by omega, atV⟩).elim
    · rintro holds ⟨j, _, hj, hv⟩
      exact huv ((holds ⟨j, by omega⟩).symm.trans hv)
  change L.measure _ = _
  rw [measure_congr eqs, sourceMarkovPathLaw_historyCylinder_eq_weight]
  simp [constructCmEFinitePathWeight, L, canonicalSourceLawFrom_initial_self]
  rfl

/-- Both crossing times are almost surely finite. Their positive-integer
geometric laws are specified by the survival probabilities at every n,
including n=0. -/
theorem fourState_cd_recurrent_and_geometric :
    sourceStateRecurrent fourStateKernel fourStateKernel_row_sum 2 ∧
    sourceStateRecurrent fourStateKernel fourStateKernel_row_sum 3 ∧
    (let L := canonicalSourceLawFrom fourStateKernel fourStateKernel_row_sum 2
     L.measure {w | actualPositiveHitTime 3 w < ⊤} = 1 ∧
     ∀ n : ℕ, L.measure {w | (n : WithTop ℕ) < actualPositiveHitTime 3 w} = (1/4 : ℝ≥0∞)^n) ∧
    (let L := canonicalSourceLawFrom fourStateKernel fourStateKernel_row_sum 3
     L.measure {w | actualPositiveHitTime 2 w < ⊤} = 1 ∧
     ∀ n : ℕ, L.measure {w | (n : WithTop ℕ) < actualPositiveHitTime 2 w} = (1/2 : ℝ≥0∞)^n) := by
  have hr := fourState_first_two_classes_closed_recurrent.2.2.2
  have hc := hr 2 (by simp)
  have hd := hr 3 (by simp)
  have cd : sourceKernelLeads fourStateKernel 2 3 :=
    fourState_leads_of_edge (by norm_num [fourStateKernel, fourStateCounts])
  have dc : sourceKernelLeads fourStateKernel 3 2 :=
    fourState_leads_of_edge (by norm_num [fourStateKernel, fourStateCounts])
  refine ⟨hc, hd, ⟨?_, fun n => ?_⟩, ⟨?_, fun n => ?_⟩⟩
  · rw [← returnProbability_finitePositivePassage]
    exact sourceStateRecurrent_reachable_hits_back _ _ hd dc
  · rw [two_state_hit_tail 2 3 (by decide) fourState_cd_closed]
    norm_num [fourStateKernel, fourStateCounts, ENNReal.coe_div]
  · rw [← returnProbability_finitePositivePassage]
    exact sourceStateRecurrent_reachable_hits_back _ _ hc cd
  · have hclosed : sourceKernelClassClosed fourStateKernel fourStateKernel_row_sum {3,2} := by
      simpa only [Set.pair_comm (3 : Fin 4) 2] using fourState_cd_closed
    rw [two_state_hit_tail 3 2 (by decide) hclosed]
    have half : fourStateKernel 3 3 = 1/2 := by
      change (((2 : NNReal)/4 : NNReal) : ℝ≥0∞) = _
      norm_num [ENNReal.coe_div, ENNReal.div_eq_inv_mul]
    rw [half]

end ProSto.Markov
