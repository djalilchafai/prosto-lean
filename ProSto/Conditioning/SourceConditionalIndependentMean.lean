import ProSto.Conditioning.SourceSignedConditionalBasicProperties
import Mathlib.Probability.Independence.Integration

/-! Source independence550–555: actual independence of sigma(X) and B gives
original event factorization, then the actual source event uniqueness proves
that conditioning gives the constant mean. Original X needs only L1. -/
open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace ProSto.Conditioning

 theorem sourceIndependent_mean_event_tests
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : Integrable X P)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (A : Set Ω) (hA : MeasurableSet[B] A) :
    (∫ ω in A, X ω ∂P)=P.real A*(∫ ω, X ω ∂P) := by
  letI : MeasurableSpace Ω := mΩ
  exact hIndep.symm.setIntegral_eq_mul hB hX.aestronglyMeasurable.aemeasurable hA
    aestronglyMeasurable_id

 theorem sourceIndependent_indicator_factorization
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : Integrable X P)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (A : Set Ω) (hA : MeasurableSet[B] A) :
    Integrable (fun ω => X ω*A.indicator (fun _ => (1:ℝ)) ω) P ∧
      (∫ ω, X ω*A.indicator (fun _ => (1:ℝ)) ω ∂P)=(∫ ω, X ω ∂P)*P.real A := by
  letI : MeasurableSpace Ω := mΩ
  have he : (fun ω => X ω*A.indicator (fun _ => (1:ℝ)) ω)=A.indicator X := by
    funext ω
    by_cases hω : ω ∈ A <;> simp [Set.indicator,hω]
  rw [he]
  refine ⟨hX.indicator (hB A hA),?_⟩
  rw [integral_indicator (hB A hA),sourceIndependent_mean_event_tests P B hB X hX hIndep A hA,mul_comm]

 theorem sourceSignedCandidate_independent_mean
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hX : Integrable X P)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P) :
    sourceSignedConditionalCandidate P B hB X hX =ᵐ[P] fun _ => ∫ ω, X ω ∂P := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨hm,hi,ht⟩ := sourceSignedCandidate_properties P B hB X hX
  apply sourceSignedConditional_unique P B hB X _ _ hm measurable_const hi (integrable_const _) ht
  intro A hA
  rw [setIntegral_const]
  exact (sourceIndependent_mean_event_tests P B hB X hX hIndep A hA).symm

 theorem sourceSignedCandidate_trivial_mean
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Integrable X P) :
    sourceSignedConditionalCandidate P ⊥ bot_le X hX =ᵐ[P] fun _ => ∫ ω, X ω ∂P := by
  exact sourceSignedCandidate_independent_mean P ⊥ bot_le X hX (indep_bot_right _)

end ProSto.Conditioning
