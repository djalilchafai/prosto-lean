import ProSto.Markov.SourceGeneralMarkovCoupling
import ProSto.Basics.UniformFairBitsModels

/-! A finite coupling with unequal initial laws and dependent coordinate chains
whose joint trajectory fails the Markov property. -/
open MeasureTheory ProbabilityTheory ProSto.Basics Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

private abbrev Bit := Fin 2
private abbrev State := Fin 5
private def bitState (b : Bit) : State := b.castLE (by decide)
private def phase (b : Bit) : ℕ → State
  | 0 => 3
  | 1 => 4
  | 2 => bitState b
  | _ + 3 => 2

private def rowChoice (s : State) (b : Bit) : State :=
  if s = 3 then 4 else if s = 4 then bitState b else 2

private def phaseKernel (s t : State) := fairBitLaw {b | rowChoice s b = t}

private lemma atomSum (f : Bit → State) : ∑' t, fairBitLaw {b | f b = t} = 1 := by
  have hf : Measurable f := measurable_of_countable f
  let hp : IsProbabilityMeasure (fairBitLaw.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; simp⟩
  have h := probabilityMeasure_atom_sum (fairBitLaw.map f) hp
  change (∑' t, fairBitLaw (f ⁻¹' {t})) = 1
  simpa only [Measure.map_apply hf (measurableSet_singleton _)] using h

private lemma historyWitness {A : Set Bit} (h : fairBitLaw A ≠ 0) : A.Nonempty := by
  by_contra! hn
  exact h (by rw [hn, measure_empty])

private lemma deterministicHistory (X : Bit → ℕ → State) (n : ℕ)
    (a : Fin (n+1) → State) (y c : State) (hn : ∀ b, X b (n+1) = c)
    (hr : ∀ b, rowChoice (a (Fin.last n)) b = c)
    (h : fairBitLaw {b | ∀ i : Fin (n+1), X b i.val = a i} ≠ 0) :
    fairBitLaw {b | (∀ i : Fin (n+1), X b i.val = a i) ∧ X b (n+1) = y} /
      fairBitLaw {b | ∀ i : Fin (n+1), X b i.val = a i} = phaseKernel (a (Fin.last n)) y := by
  by_cases he : c = y
  · simp [phaseKernel, hn, hr, he, ENNReal.div_self h (measure_ne_top _ _)]
  · simp [phaseKernel, hn, hr, he]

private lemma phaseHistory (d n : ℕ) (a : Fin (n+1) → State) (y : State)
    (h : fairBitLaw {b | ∀ i : Fin (n+1), phase b (i.val+d) = a i} ≠ 0) :
    fairBitLaw {b | (∀ i : Fin (n+1), phase b (i.val+d) = a i) ∧ phase b (n+1+d) = y} /
      fairBitLaw {b | ∀ i : Fin (n+1), phase b (i.val+d) = a i} = phaseKernel (a (Fin.last n)) y := by
  obtain ⟨w,hw⟩ := historyWitness h
  have last : phase w (n+d) = a (Fin.last n) := hw (Fin.last n)
  rcases Nat.lt_or_ge (n+d) 2 with early | late
  · interval_cases k : n+d
    · apply deterministicHistory (fun b i => phase b (i+d)) n a y 4 _ _ h
      · intro b; rw [show n+1+d = 1 by omega]; rfl
      · rw [← last]; intro b; rfl
    · have hist (b : Bit) (i : Fin (n+1)) : phase b (i.val+d) = a i := by
        rw [← hw i]
        have small : i.val + d ≤ 1 := by have := i.isLt; omega
        interval_cases j : i.val+d <;> rfl
      simp only [hist,forall_const,true_and, Set.ofPred_true,measure_univ,div_one]
      rw [← last,show n+1+d=2 by omega]
      rfl
  · apply deterministicHistory (fun b i => phase b (i+d)) n a y 2 _ _ h
    · intro b; rw [show n+1+d=(n+d-2)+3 by omega]; rfl
    · rw [← last]
      rcases eq_or_lt_of_le late with eq | lt
      · rw [← eq]
        fin_cases w <;> decide
      · rw [show n+d=(n+d-3)+3 by omega]
        intro b; rfl

private def phaseChain (d : ℕ) : SourceMarkovProcess Bit State where
  measure := fairBitLaw
  probability := inferInstance
  trajectory := fun b n => phase b (n+d)
  measurable_trajectory := measurable_of_countable _
  initialLaw := fun y => fairBitLaw {b | phase b d = y}
  initialLaw_sum := atomSum _
  transition := phaseKernel
  transition_row_sum := fun s => atomSum (rowChoice s)
  initial_atom := by simp
  markov_conditional := phaseHistory d

private def paths (b : Bit) (n : ℕ) := (phase b (n+2),phase b n)
private def word (b : Bit) : Fin 2 → State × State := ![(bitState b,3),(2,4)]

private lemma firstTwo (b w : Bit) : (∀ i : Fin 2, paths w i.val = word b i) ↔ w=b := by
  fin_cases b <;> fin_cases w <;> decide

private lemma cannotBeJointChain (J : SourceMarkovProcess Bit (State × State))
    (hm : J.measure = fairBitLaw) (ht : J.trajectory = paths) : False := by
  have first (b : Bit) : {w | ∀ i : Fin 2, J.trajectory w i.val = word b i} = {b} := by
    ext w
    exact ht ▸ firstTwo b w
  have pos (b : Bit) : fairBitLaw {b} ≠ 0 := by
    fin_cases b <;> norm_num [fairBitLaw]
  have step0 : {w | (∀ i : Fin 2, J.trajectory w i.val = word 0 i) ∧ J.trajectory w 2 = (2,0)} = {0} := by
    rw [ht]; ext w; fin_cases w <;> decide
  have step1 : {w | (∀ i : Fin 2, J.trajectory w i.val = word 1 i) ∧ J.trajectory w 2 = (2,0)} = ∅ := by
    rw [ht]; ext w; fin_cases w <;> decide
  have cond (b : Bit) := J.markov_conditional 1 (word b) (2,0) (by rw [first,hm]; exact pos b)
  have h0 := cond 0
  have h1 := cond 1
  rw [step0,first,hm,ENNReal.div_self (pos 0) (measure_ne_top _ _)] at h0
  rw [step1,first,hm,measure_empty,ENNReal.zero_div] at h1
  exact zero_ne_one (h1.trans h0.symm)

theorem source_coupling_joint_nonmarkov :
    ∃ (P : Measure (Fin 2)) (S R : SourceMarkovProcess (Fin 2) (Fin 5))
      (Z : Fin 2 → ℕ → Fin 5 × Fin 5),
      IsProbabilityMeasure P ∧ S.measure = P ∧ R.measure = P ∧ R.transition = S.transition ∧
      Z = (fun ω n => (S.trajectory ω n,R.trajectory ω n)) ∧ IsSourceKernelCoupling P S.transition Z ∧
      S.initialLaw ≠ R.initialLaw ∧ ¬IndepFun S.trajectory R.trajectory P ∧
      ¬∃ J : SourceMarkovProcess (Fin 2) (Fin 5 × Fin 5), J.measure = P ∧ J.trajectory = Z := by
  refine ⟨fairBitLaw,phaseChain 2,phaseChain 0,paths,inferInstance,rfl,rfl,rfl,rfl,
    ⟨phaseChain 2,phaseChain 0,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · intro eq
    have e := congrFun eq 3
    change fairBitLaw {b | bitState b = 3} = fairBitLaw {b : Bit | (3 : State) = 3} at e
    have no : {b : Bit | bitState b = 3} = ∅ := by ext b; fin_cases b <;> decide
    simp [no] at e
  · intro hi
    have h := (hi.comp (measurable_pi_apply 0) (measurable_pi_apply 2)).measure_inter_preimage_eq_mul
      {0} {0} (measurableSet_singleton _) (measurableSet_singleton _)
    change fairBitLaw ((bitState ⁻¹' {0}) ∩ (bitState ⁻¹' {0})) =
      fairBitLaw (bitState ⁻¹' {0}) * fairBitLaw (bitState ⁻¹' {0}) at h
    have hb : bitState ⁻¹' {0} = {0} := by ext b; change bitState b = 0 ↔ b = 0; fin_cases b <;> decide
    norm_num [hb,fairBitLaw] at h
    have hh := congrArg ENNReal.toReal h
    norm_num [ENNReal.toReal_mul,ENNReal.toReal_inv] at hh
  · rintro ⟨J,hm,ht⟩
    exact cannotBeJointChain J hm ht

end ProSto.Markov
