import ProSto.Brownian.SimpleWalkReflectionActualModel

/-! French1193–1201 / English1175–1181, D17: the printed atom-corrected
reflection formula for the standard zero-start symmetric simple walk on ℤ,
on its original probability space. Finite-word/reflection/maximum laws are
not hypotheses. The source's unspecified broader process class and statistical
application prose remain separate; the English extension prose is not labelled
false merely for omitting the explicit discrete formula. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian
open SimpleWalkReflection

theorem simpleWalkReflection_full_source {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℤ)
    (hX : ∀ n, Measurable (X n)) (h0 : X 0 =ᵐ[P] 0)
    (hind : iIndepFun (increments X) P)
    (hlaw : ∀ i, HasLaw (increments X i) incrementLaw P) :
    (∀ n, Measurable (pathMaximum X n)) ∧
    (∀ n : ℕ, ∀ a : ℤ, 1 ≤ a →
      P {ω | a ≤ pathMaximum X n ω}=P {ω | a ≤ X n ω}+P {ω | a<X n ω}) := by
  refine ⟨pathMaximum_measurable X hX,?_⟩
  intro n a ha
  exact original_reflection P X h0 hind hlaw n a (by omega)

theorem simpleWalkReflection_original_space {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℤ)
    (hX : ∀ n, Measurable (X n)) (h0 : X 0 =ᵐ[P] 0)
    (hind : iIndepFun (increments X) P)
    (hlaw : ∀ i, HasLaw (increments X i) incrementLaw P) (n : ℕ) (a : ℤ) (ha : 1 ≤ a) :
    P {ω | a ≤ pathMaximum X n ω}=P {ω | a ≤ X n ω}+P {ω | a<X n ω} :=
  (simpleWalkReflection_full_source P X hX h0 hind hlaw).2 n a ha

/-- Genuine infinite iid model: all primitive source conditions and the
one-step terminal-atom boundary are derived, not assumed. -/
theorem simpleWalkReflection_actual_source_model :
    IsProbabilityMeasure Actual.P ∧
    (∀ n, Measurable (Actual.walk 0 n)) ∧ (∀ ω, Actual.walk 0 0 ω=0) ∧
    iIndepFun (increments (Actual.walk 0)) Actual.P ∧
    (∀ n, HasLaw (increments (Actual.walk 0) n) incrementLaw Actual.P) ∧
    Actual.P {ω | (1 : ℤ) ≤ pathMaximum (Actual.walk 0) 1 ω}=(1/2 : ℝ≥0∞) ∧
    Actual.P {ω | (1 : ℤ) ≤ Actual.walk 0 1 ω}=(1/2 : ℝ≥0∞) ∧
    Actual.P {ω | (1 : ℤ)<Actual.walk 0 1 ω}=0 ∧
    Actual.P {ω | (1 : ℤ) ≤ pathMaximum (Actual.walk 0) 1 ω}≠
      2*Actual.P {ω | (1 : ℤ) ≤ Actual.walk 0 1 ω} :=
  ⟨inferInstance,Actual.source_model⟩
end ProSto.Brownian
