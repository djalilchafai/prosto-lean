import ProSto.Basics.UniformFairBitsDigitInverse

/-! ch-rappels:70–75 asks a representation problem, then states equivalence
between uniform input and countably many fair bits. The predicates below do
not assert that every law on an arbitrary measurable target is representable.
Their equivalence keeps that target completely arbitrary. No computational
complexity optimality statement is asserted. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Basics

def UniformSimulable {E : Type*} [MeasurableSpace E] (μ : Measure E) : Prop :=
  ∃ f : ℝ → E, Measurable f ∧ HasLaw f μ uniformUnitLaw

def FairBitSimulable {E : Type*} [MeasurableSpace E] (μ : Measure E) : Prop :=
  ∃ f : FairBitSequence → E, Measurable f ∧ HasLaw f μ fairBitSequenceLaw

theorem uniform_fair_bits_representation_equivalence {E : Type*} [MeasurableSpace E]
    (μ : Measure E) : UniformSimulable μ ↔ FairBitSimulable μ := by
  constructor
  · rintro ⟨f,hf,hLaw⟩
    exact ⟨f ∘ fairBitsValue,hf.comp fairBitsValue_measurable,
      hLaw.comp fairBitsValue_has_uniform_law⟩
  · rintro ⟨f,hf,hLaw⟩
    exact ⟨f ∘ uniformBinaryDigits,hf.comp uniformBinaryDigits_measurable,
      hLaw.comp uniformBinaryDigits_has_fair_sequence_law⟩

theorem uniformBinaryDigits_value_ae :
    (fun x => fairBitsValue (uniformBinaryDigits x)) =ᵐ[uniformUnitLaw] id := by
  have hmem : ∀ᵐ x ∂uniformUnitLaw, x ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hne : ∀ᵐ x ∂uniformUnitLaw, x≠1 := by
    rw [ae_iff]
    simpa using uniformUnitLaw_singleton 1
  filter_upwards [hmem,hne] with x hx hn
  exact fairBitsValue_uniformBinaryDigits x ⟨hx.1,lt_of_le_of_ne hx.2 hn⟩

theorem uniform_fair_bits_original_uniform_to_bits
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → ℝ) (hm : Measurable U) (hU : HasLaw U uniformUnitLaw P) :
    HasLaw (uniformBinaryDigits ∘ U) fairBitSequenceLaw P ∧
    (∀ n : ℕ, HasLaw (fun ω => uniformBinaryDigits (U ω) n) fairBitLaw P) ∧
    iIndepFun (fun n ω => uniformBinaryDigits (U ω) n) P ∧
    (fun ω => fairBitsValue (uniformBinaryDigits (U ω))) =ᵐ[P] U := by
  have hj : HasLaw (uniformBinaryDigits ∘ U) fairBitSequenceLaw P :=
    uniformBinaryDigits_has_fair_sequence_law.comp hU
  have hn (n : ℕ) : HasLaw (fun ω => uniformBinaryDigits (U ω) n) fairBitLaw P :=
    (fairBitSequenceLaw_coordinate n).comp hj
  have hraw : Measurable (fun ω n => uniformBinaryDigits (U ω) n) :=
    uniformBinaryDigits_measurable.comp hm
  have hi : iIndepFun (fun n ω => uniformBinaryDigits (U ω) n) P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hn hraw.aemeasurable).mpr hj
  refine ⟨hj,hn,hi,?_⟩
  exact (hU.ae_iff (measurableSet_setOfPred.1 (measurableSet_eq_fun
    (fairBitsValue_measurable.comp uniformBinaryDigits_measurable) measurable_id))).mpr
      uniformBinaryDigits_value_ae

theorem uniform_fair_bits_original_iid_bits_to_uniform
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℕ → Ω → Fin 2) (hm : ∀ n, Measurable (B n)) (hi : iIndepFun B P)
    (hB : ∀ n, HasLaw (B n) fairBitLaw P) :
    HasLaw (fun ω => fairBitsValue (fun n => B n ω)) uniformUnitLaw P := by
  have hj : HasLaw (fun ω n => B n ω) fairBitSequenceLaw P :=
    hi.hasLaw_infinitePi hB (measurable_pi_iff.mpr hm).aemeasurable
  exact fairBitsValue_has_uniform_law.comp hj

theorem uniform_fair_bits_source_models :
    HasLaw fairBitsValue uniformUnitLaw fairBitSequenceLaw ∧
    HasLaw uniformBinaryDigits fairBitSequenceLaw uniformUnitLaw ∧
    (∀ n : ℕ, HasLaw (fun x => uniformBinaryDigits x n) fairBitLaw uniformUnitLaw) ∧
    iIndepFun (fun n x => uniformBinaryDigits x n) uniformUnitLaw := by
  have h := uniform_fair_bits_original_uniform_to_bits uniformUnitLaw id measurable_id
    (show HasLaw (id : ℝ → ℝ) uniformUnitLaw uniformUnitLaw from
      ⟨measurable_id.aemeasurable,Measure.map_id⟩)
  exact ⟨fairBitsValue_has_uniform_law,uniformBinaryDigits_has_fair_sequence_law,h.2.1,h.2.2.1⟩

end ProSto.Basics
