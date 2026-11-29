import ProSto.Conditioning.SourceConditionalExpectationRNDerivative
import ProSto.Conditioning.SourceConditionalExpectationWeightedMeasure

/-! The Radon–Nikodým construction in ch-conditionnement.tex, lines
1198–1205. The derivative defines the desired version even when X was
already measurable for the conditioning σ-algebra. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

/-- On any sub-σ-algebra B the derivative of the finite weighted measure
with respect to the original probability, both trimmed to B, has exactly
the source restricted integrals and is the unique conditional expectation
up to almost-sure equality. -/
theorem source_trimmed_rn_derivative_conditional_expectation
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) (hi : (∫⁻ ω, X ω ∂P) < ∞) :
    let Q := (P.withDensity X).trim hB
    let Y := Q.rnDeriv (P.trim hB)
    Measurable[B] Y ∧ (∫⁻ ω, Y ω ∂P) < ∞ ∧
    (∀ A : Set Ω, MeasurableSet[B] A →
      Q A = ∫⁻ ω in A, Y ω ∂P) ∧
    (∀ A : Set Ω, MeasurableSet[B] A →
      Q A = ∫⁻ ω, A.indicator Y ω ∂P) ∧ Y =ᵐ[P] P⁻[X|B] ∧
    (∀ Z : Ω → ℝ≥0∞, Measurable[B] Z →
      ((∀ A : Set Ω, MeasurableSet[B] A → Q A = ∫⁻ ω in A, Z ω ∂P) ↔ Z =ᵐ[P] Y)) := by
  intro Q Y
  let _ : MeasurableSpace Ω := mΩ
  have hweighted := source_conditional_weighted_measure P X hX hi
  let _ : IsFiniteMeasure (P.withDensity X) := hweighted.1
  let _ : IsFiniteMeasure Q :=
    inferInstanceAs (IsFiniteMeasure ((P.withDensity X).trim hB))
  have hac : Q ≪ (P.trim hB) := Measure.AbsolutelyContinuous.trim hweighted.2.1 hB
  have hm : Measurable[B] Y := Measure.measurable_rnDeriv _ _
  have hQA (A : Set Ω) (hA : MeasurableSet[B] A) :
      Q A = ∫⁻ ω in A, X ω ∂P := by
    rw [show Q = (P.withDensity X).trim hB from rfl,
      trim_measurableSet_eq hB hA, withDensity_apply X (hB A hA)]
  have hY (A : Set Ω) (hA : MeasurableSet[B] A) : Q A = ∫⁻ ω in A, Y ω ∂P := by
    rw [← setLIntegral_trim hB hm hA]
    exact (Measure.setLIntegral_rnDeriv' hac hA).symm
  have hcond := ae_eq_condLExp hB P X hm (fun A hA => (hY A hA).symm.trans (hQA A hA))
  have htot : ∫⁻ ω, Y ω ∂P = ∫⁻ ω, X ω ∂P := by
    simpa only [setLIntegral_univ] using (hY univ .univ).symm.trans (hQA univ .univ)
  refine ⟨hm,htot.trans_lt hi,hY,fun A hA => ?_,hcond,?_⟩
  · rw [lintegral_indicator (hB A hA)]
    exact hY A hA
  · intro Z hZ
    constructor
    · intro hz
      exact (ae_eq_condLExp hB P X hZ (fun A hA => (hz A hA).symm.trans (hQA A hA))).trans
        hcond.symm
    · intro hz A hA
      exact (hY A hA).trans (lintegral_congr_ae (ae_restrict_of_ae hz.symm))

/-- Mathlib chooses X itself when it is B-measurable and the trimmed RN
derivative otherwise. The preceding theorem covers the derivative almost
everywhere on both branches. -/
theorem source_conditional_rn_representative_branches
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → ℝ≥0∞) :
    (Measurable[B] X → P⁻[X|B] = X) ∧
    (¬ Measurable[B] X → P⁻[X|B] = ((P.withDensity X).trim hB).rnDeriv (P.trim hB)) :=
  ⟨condLExp_eq_self hB P,condLExp_of_not_sub_sigma_measurable hB P⟩

end ProSto.Conditioning
