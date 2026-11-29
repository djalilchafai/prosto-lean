import ProSto.Basics.UniformFairBitsBoundaries

/-! Source ch-rappels:70–75, mathematical equivalence of the two input
representations. The arbitrary-target existence problem remains an existence
predicate, not a universal-realization theorem; no standard-Borel assumption
or algorithmic-optimality conclusion is inserted. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Basics

theorem uniform_fair_bits_closed_representation_equivalence
    {E : Type*} [MeasurableSpace E] (μ : Measure E) :
    UniformSimulable μ ↔ FairBitSimulable μ := by
  constructor
  · rintro ⟨f,hf,hLaw⟩
    exact ⟨f ∘ fairBitsValue,hf.comp fairBitsValue_measurable,
      hLaw.comp fairBitsValue_has_uniform_law⟩
  · rintro ⟨f,hf,hLaw⟩
    exact ⟨f ∘ uniformClosedBinaryDigits,hf.comp uniformClosedBinaryDigits_measurable,
      hLaw.comp uniformClosedBinaryDigits_has_fair_sequence_law⟩

theorem uniform_fair_bits_closed_pointwise_representation
    {E : Type*} (f : ℝ → E) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    f (fairBitsValue (uniformClosedBinaryDigits x))=f x :=
  congrArg f (fairBitsValue_uniformClosedBinaryDigits x hx)

theorem uniform_fair_bits_simulation_source
    {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    (UniformSimulable μ ↔ FairBitSimulable μ) ∧
    IsProbabilityMeasure uniformUnitLaw ∧ IsProbabilityMeasure fairBitSequenceLaw ∧
    Measurable fairBitsValue ∧ HasLaw fairBitsValue uniformUnitLaw fairBitSequenceLaw ∧
    Measurable uniformClosedBinaryDigits ∧
    HasLaw uniformClosedBinaryDigits fairBitSequenceLaw uniformUnitLaw ∧
    (∀ x ∈ Icc (0:ℝ) 1, fairBitsValue (uniformClosedBinaryDigits x)=x) ∧
    (∀ n : ℕ, HasLaw (fun x => uniformBinaryDigits x n) fairBitLaw uniformUnitLaw) ∧
    iIndepFun (fun n x => uniformBinaryDigits x n) uniformUnitLaw ∧
    (fun ω => uniformBinaryDigits (fairBitsValue ω)) =ᵐ[fairBitSequenceLaw] id ∧
    fairBitSequenceLaw {ω | ∃ n : ℕ, ∀ k : ℕ, ω (k+n)=1}=0 ∧
    uniformUnitLaw uniformNonnegativeDyadics=0 := by
  exact ⟨uniform_fair_bits_closed_representation_equivalence μ,inferInstance,inferInstance,
    fairBitsValue_measurable,fairBitsValue_has_uniform_law,
    uniformClosedBinaryDigits_measurable,uniformClosedBinaryDigits_has_fair_sequence_law,
    fairBitsValue_uniformClosedBinaryDigits,uniform_fair_bits_source_models.2.2.1,
    uniform_fair_bits_source_models.2.2.2,fairBits_digits_value_ae,
    fairBits_eventually_one_null,uniformUnitLaw_dyadics_null⟩

end ProSto.Basics
