import ProSto.Conditioning.DiscretePartitionSourceIdentification
import ProSto.Conditioning.DiscreteConditionalApproximationOnEvents
import ProSto.Conditioning.SourceConditionalUniqueness

/-! Literal discrete construction on sigma(B_n), ch-conditionnement.tex205–279.
This endpoint is exactly the SIGNED INTEGRABLE branch. The positive extended
nonintegrable formula remains a separate source obligation. The source mass
sum gives the AE cover; index/generated identification is derived. -/
open MeasureTheory Set Filter
open scoped ENNReal
namespace ProSto.Conditioning

theorem discrete_system_complete_ae_cover
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ → Set Ω) (hB : ∀ n, MeasurableSet (B n))
    (hD : Pairwise fun i j => Disjoint (B i) (B j))
    (hMass : (∑' n, μ (B n)) = 1) : ∀ᵐ ω ∂μ, ω ∈ ⋃ n, B n := by
  apply ae_iff.mpr
  change μ ((⋃ n, B n)ᶜ) = 0
  rw [measure_compl (MeasurableSet.iUnion hB),measure_iUnion hD hB,hMass,measure_univ]
  simp
  exact measure_ne_top _ _

theorem discrete_integrable_conditional_generated_source_theorem
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ → Set Ω) (hB : ∀ n, MeasurableSet (B n))
    (hD : Pairwise fun i j => Disjoint (B i) (B j))
    (hMass : (∑' n, μ (B n)) = 1) (X : Ω → ℝ) (hX : Integrable X μ) :
    ∃ hG : (MeasurableSpace.generateFrom (Set.range B)) ≤ mΩ,
      Measurable[(MeasurableSpace.generateFrom (Set.range B))] (discreteConditionalCandidate μ B X) ∧
      Integrable (discreteConditionalCandidate μ B X) μ ∧
      (∀ A : Set Ω, MeasurableSet[(MeasurableSpace.generateFrom (Set.range B))] A →
        ∫ ω in A, discreteConditionalCandidate μ B X ω ∂μ = ∫ ω in A, X ω ∂μ) ∧
      (discreteConditionalCandidate μ B X =ᵐ[μ] sourceSignedConditionalCandidate μ (MeasurableSpace.generateFrom (Set.range B)) hG X hX) ∧
      (∀ ω, discreteConditionalCandidate μ B X ω =
        ∑' n, discreteAtomAverage μ B X n * Set.indicator (B n) (fun _ : Ω => (1 : ℝ)) ω) ∧
      (∀ n ω, ω ∈ B n → discreteConditionalCandidate μ B X ω = discreteAtomAverage μ B X n) := by
  have hG : (MeasurableSpace.generateFrom (Set.range B)) ≤ mΩ := MeasurableSpace.generateFrom_le (by rintro _ ⟨n,rfl⟩; exact hB n)
  have hCover := discrete_system_complete_ae_cover μ B hB hD hMass
  have hm : Measurable[(MeasurableSpace.generateFrom (Set.range B))] (discreteConditionalCandidate μ B X) := by
    rw [← partitionSigma_discreteAtomIndex_eq_generateFrom B hD]
    exact measurable_discreteConditionalCandidate μ B X
  have hi := integrable_discreteConditionalCandidate μ B X hB hD hCover hX
  have ht (A : Set Ω) (hA : MeasurableSet[(MeasurableSpace.generateFrom (Set.range B))] A) :
      ∫ ω in A, discreteConditionalCandidate μ B X ω ∂μ = ∫ ω in A, X ω ∂μ := by
    apply discreteConditionalCandidate_approximation_on_event μ B X hB hD hCover hX A
    rwa [partitionSigma_discreteAtomIndex_eq_generateFrom B hD]
  have hp := sourceSignedCandidate_properties μ (MeasurableSpace.generateFrom (Set.range B)) hG X hX
  refine ⟨hG,hm,hi,ht,?_,discreteConditionalCandidate_eq_tsum μ B X hD,?_⟩
  · exact sourceSignedConditional_unique μ (MeasurableSpace.generateFrom (Set.range B)) hG X _ _ hm hp.1 hi hp.2.1 ht hp.2.2
  · intro n ω hω
    exact discreteConditionalCandidate_eq_average_on_atom μ B X hD hω

end ProSto.Conditioning
