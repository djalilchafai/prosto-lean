import ProSto.Conditioning.DiscretePositiveConditionalCandidate

/-! Extended-positive source atom averaging: verify the displayed candidate
on all generated events by countable assembly of the actual atom tests.
The AE cover is derived from the source mass sum, not assumed. This completes
the positive branch of the discrete construction, ch-conditionnement249–279. -/
open MeasureTheory Set Filter
open scoped ENNReal
namespace ProSto.Conditioning

theorem discrete_generated_event_ae_subunion
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ → Set Ω) (hB : ∀ n, MeasurableSet (B n))
    (hD : Pairwise fun i j => Disjoint (B i) (B j)) (hMass : (∑' n, μ (B n)) = 1)
    (A : Set Ω) (hA : MeasurableSet[MeasurableSpace.generateFrom (Set.range B)] A) :
    ∃ I : Set ℕ, A =ᵐ[μ] ⋃ n ∈ I, B n := by
  have ha : MeasurableSet[partitionSigma (discreteAtomIndex B)] A := by
    rwa [partitionSigma_discreteAtomIndex_eq_generateFrom B hD]
  obtain ⟨J,_,hJ⟩ := MeasurableSpace.measurableSet_comap.mp ha
  let I : Set ℕ := {n | some n ∈ J}
  refine ⟨I,?_⟩
  filter_upwards [discrete_system_complete_ae_cover μ B hB hD hMass] with ω hω
  apply propext
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hω
  have hi := (discreteAtomIndex_eq_some_iff B hD ω n).mpr hn
  have haω : ω ∈ A ↔ some n ∈ J := by
    rw [← hJ]
    change discreteAtomIndex B ω ∈ J ↔ some n ∈ J
    rw [hi]
  rw [haω]
  constructor
  · intro h
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨h,hn⟩⟩
  · intro h
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp h
    obtain ⟨hmJ,hmω⟩ := Set.mem_iUnion.mp hm
    have he : m=n := Option.some.inj (((discreteAtomIndex_eq_some_iff B hD ω m).mpr hmω).symm.trans hi)
    exact he ▸ hmJ

theorem discretePositiveConditionalCandidate_event_test
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ → Set Ω) (X : Ω → ℝ≥0∞) (hB : ∀ n, MeasurableSet (B n))
    (hD : Pairwise fun i j => Disjoint (B i) (B j)) (hMass : (∑' n, μ (B n)) = 1)
    (A : Set Ω) (hA : MeasurableSet[MeasurableSpace.generateFrom (Set.range B)] A) :
    ∫⁻ ω in A, discretePositiveConditionalCandidate μ B X ω ∂μ = ∫⁻ ω in A, X ω ∂μ := by
  obtain ⟨I,hI⟩ := discrete_generated_event_ae_subunion μ B hB hD hMass A hA
  have hrestr := Measure.restrict_congr_set hI
  rw [hrestr]
  rw [lintegral_biUnion (Set.to_countable I) (fun n _ => hB n)
      (fun i _ j _ hij => hD hij),
    lintegral_biUnion (Set.to_countable I) (fun n _ => hB n) (fun i _ j _ hij => hD hij)]
  exact tsum_congr fun n => discretePositiveConditionalCandidate_atom_test μ B X hB hD n

theorem discrete_positive_conditional_generated_source_theorem
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ → Set Ω) (hB : ∀ n, MeasurableSet (B n))
    (hD : Pairwise fun i j => Disjoint (B i) (B j))
    (hMass : (∑' n, μ (B n)) = 1) (X : Ω → ℝ≥0∞) (hX : Measurable X) :
    ∃ hG : MeasurableSpace.generateFrom (Set.range B) ≤ mΩ,
      Measurable[MeasurableSpace.generateFrom (Set.range B)] (discretePositiveConditionalCandidate μ B X) ∧
      (∀ A : Set Ω, MeasurableSet[MeasurableSpace.generateFrom (Set.range B)] A →
        ∫⁻ ω in A, discretePositiveConditionalCandidate μ B X ω ∂μ = ∫⁻ ω in A, X ω ∂μ) ∧
      (discretePositiveConditionalCandidate μ B X =ᵐ[μ]
        sourcePositiveConditionalCandidate μ (MeasurableSpace.generateFrom (Set.range B)) hG X hX) ∧
      (∫⁻ ω, discretePositiveConditionalCandidate μ B X ω ∂μ = ∫⁻ ω, X ω ∂μ) := by
  have hG : MeasurableSpace.generateFrom (Set.range B) ≤ mΩ :=
    MeasurableSpace.generateFrom_le (by rintro _ ⟨n,rfl⟩; exact hB n)
  have hm := discretePositiveConditionalCandidate_measurable μ B X
  have ht := discretePositiveConditionalCandidate_event_test μ B X hB hD hMass
  refine ⟨hG,hm,ht,?_,?_⟩
  · exact sourcePositiveConditional_unique μ _ hG X _ _ hm
      (sourcePositiveCandidate_measurable μ _ hG X hX) ht
      (sourcePositiveCandidate_setLIntegral_eq μ _ hG X hX)
  · simpa using ht Set.univ MeasurableSet.univ

end ProSto.Conditioning
