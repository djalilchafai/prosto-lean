import ProSto.Basics.StableUniversalityIidLowEvents

/-! Actual exactly-one-positive-large-atom events and their probabilities. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hi : iIndepFun X P)
    (hl : ∀ i, HasLaw (X i) stableUniversalityLacunaryLaw P)

def stableUniversalitySingleEvent (k n : ℕ) (j : Fin n) : Set Ω :=
  {ω | ∀ i : Fin n, if i=j then X i.val ω=stableUniversalityAtom k else |X i.val ω|<stableUniversalityAtom k}

lemma stableUniversalitySingleEvent_measurable (hm : ∀ i, Measurable (X i)) (k n : ℕ) (j : Fin n) :
    MeasurableSet (stableUniversalitySingleEvent X k n j) := by
  have he : stableUniversalitySingleEvent X k n j=
      ⋂ i : Fin n, {ω | if i=j then X i.val ω=stableUniversalityAtom k else |X i.val ω|<stableUniversalityAtom k} := by
    ext ω
    simp [stableUniversalitySingleEvent]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  by_cases hij : i=j
  · simpa only [hij,ite_true] using measurableSet_eq_fun (hm i.val) measurable_const
  · simp only [hij,ite_false]
    exact measurableSet_lt (continuous_abs.measurable.comp (hm i.val)) measurable_const

include hi hl in
lemma stableUniversalitySingleEvent_probability (k n : ℕ) (j : Fin n) :
    P.real (stableUniversalitySingleEvent X k n j)=
      (stableUniversalityWeight k/2)*(1-stableUniversalityTail k)^(n-1) := by
  let sets : Fin n → Set ℝ := fun i => if i=j then {stableUniversalityAtom k} else {x | |x|<stableUniversalityAtom k}
  have hsets (i : Fin n) : MeasurableSet (sets i) := by
    dsimp [sets]
    split_ifs <;> first | exact measurableSet_singleton _ | exact stableUniversalityLow_measurable k
  have he := (hi.precomp Fin.val_injective).measure_inter_preimage_eq_mul Finset.univ
    (sets := sets) (fun i _ => hsets i)
  have he' := congrArg ENNReal.toReal he
  have ht (i : Fin n) : P.real (X i.val ⁻¹' sets i)=
      if i=j then stableUniversalityWeight k/2 else 1-stableUniversalityTail k := by
    have ht : P.real (X i.val ⁻¹' sets i)=stableUniversalityLacunaryLaw.real (sets i) := by
      rw [←(hl i.val).map_eq,map_measureReal_apply_of_aemeasurable (hl i.val).aemeasurable (hsets i)]
    dsimp [sets] at ht ⊢
    by_cases hij : i=j
    · simp only [hij,ite_true] at ht ⊢
      exact ht.trans (stableUniversalityLacunaryLaw_positive_atom k)
    · simp only [hij,ite_false] at ht ⊢
      exact ht.trans (stableUniversalityLacunaryLaw_low_probability k)
  have hset : (⋂ i ∈ (Finset.univ : Finset (Fin n)), X i.val ⁻¹' sets i)=stableUniversalitySingleEvent X k n j := by
    ext ω
    simp only [mem_iInter,Finset.mem_univ,true_implies,mem_preimage,stableUniversalitySingleEvent,mem_ofPred_eq]
    apply forall_congr'
    intro i
    dsimp [sets]
    split_ifs <;> simp
  rw [hset] at he'
  simp only [ENNReal.toReal_prod,←measureReal_def,ht] at he'
  rw [he',←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [ite_true]
  have hp : (∏ i ∈ (Finset.univ : Finset (Fin n)).erase j,
      if i=j then stableUniversalityWeight k/2 else 1-stableUniversalityTail k)=
      (1-stableUniversalityTail k)^(n-1) := by
    have hi' : ∀ i ∈ (Finset.univ : Finset (Fin n)).erase j, i≠j := fun i hi => (Finset.mem_erase.mp hi).1
    simp only [Finset.prod_congr rfl (fun i hi => ite_eq_right (hi' i hi)),Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin]
  rw [hp]

end ProSto.Basics
