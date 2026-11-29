import ProSto.Conditioning.OriginalAmbientAEEventSigma
import ProSto.Conditioning.BernoulliLawAmbientRepresentative

/-! The precise original-ambient event-class reading of the Bernoulli
four-event example231–232. Raw binary equality and the law-only raw-sigma
boundary remain the separately accepted results. This object contains
only ambient measurable events modulo original P-null differences. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceBernoulli_ambient_ae_event_iff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B A : Set Ω) :
    MeasurableSet[sourceAmbientAEEventSigma P
      (MeasurableSpace.comap (sourceBernoulliObservation B) inferInstance)] A ↔
      MeasurableSet[mΩ] A ∧
        (sourceAmbientAEEventEquivalent P A ∅ ∨ sourceAmbientAEEventEquivalent P A B ∨
          sourceAmbientAEEventEquivalent P A Bᶜ ∨ sourceAmbientAEEventEquivalent P A univ) := by
  constructor
  · rintro ⟨hA,S,hS,he⟩
    refine ⟨hA,?_⟩
    rcases (sourceBernoulli_measurable_event_iff B S).mp hS with h|h|h|h
    · exact Or.inl (h ▸ he)
    · exact Or.inr (Or.inl (h ▸ he))
    · exact Or.inr (Or.inr (Or.inl (h ▸ he)))
    · exact Or.inr (Or.inr (Or.inr (h ▸ he)))
  · rintro ⟨hA,he|he|he|he⟩
    · exact ⟨hA,∅,@MeasurableSet.empty Ω (MeasurableSpace.comap (sourceBernoulliObservation B) inferInstance),he⟩
    · exact ⟨hA,B,(sourceBernoulli_measurable_event_iff B B).mpr (Or.inr (Or.inl rfl)),he⟩
    · exact ⟨hA,Bᶜ,(sourceBernoulli_measurable_event_iff B Bᶜ).mpr (Or.inr (Or.inr (Or.inl rfl))),he⟩
    · exact ⟨hA,univ,@MeasurableSet.univ Ω (MeasurableSpace.comap (sourceBernoulliObservation B) inferInstance),he⟩

 theorem sourceBernoulli_ambient_ae_sigma_eq_sup_null {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (B : Set Ω) (hB : MeasurableSet B) :
    sourceAmbientAEEventSigma P (MeasurableSpace.comap (sourceBernoulliObservation B) inferInstance)=
      MeasurableSpace.generateFrom {B} ⊔ sourceNullGeneratedSigma P := by
  have hm : Measurable (sourceBernoulliObservation B) := measurable_const.indicator hB
  rw [sourceAmbientAEEventSigma_eq_sup_null P _ hm.comap_le,sourceBernoulliObservation_comap]

 theorem sourceBernoulli_hasLaw_original_ambient_ae_sigma {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (p : unitInterval)
    (hY : HasLaw Y (bernoulliMeasure (0 : ℝ) 1 p) P) :
    ∃ B : Set Ω, MeasurableSet B ∧ Measurable (sourceBernoulliObservation B) ∧
      Y =ᵐ[P] sourceBernoulliObservation B ∧
      HasLaw (sourceBernoulliObservation B) (bernoulliMeasure (0 : ℝ) 1 p) P ∧
      P B=((unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0) : ℝ≥0∞) ∧
      P Bᶜ=((unitInterval.toNNReal p : ℝ≥0) : ℝ≥0∞) ∧
      sourceAmbientAEEventSigma P (MeasurableSpace.comap Y inferInstance)=
        MeasurableSpace.generateFrom {B} ⊔ sourceNullGeneratedSigma P ∧
      ∀ A : Set Ω, MeasurableSet[sourceAmbientAEEventSigma P (MeasurableSpace.comap Y inferInstance)] A ↔
        MeasurableSet[mΩ] A ∧
          (sourceAmbientAEEventEquivalent P A ∅ ∨ sourceAmbientAEEventEquivalent P A B ∨
            sourceAmbientAEEventEquivalent P A Bᶜ ∨ sourceAmbientAEEventEquivalent P A univ) := by
  obtain ⟨B,hB,hObs,he,hLaw,hPB,hPBc⟩ := sourceBernoulli_hasLaw_ambient_indicator p hY
  have hSigma := sourceAmbientAEEventSigma_comap_congr P Y (sourceBernoulliObservation B) he
  refine ⟨B,hB,hObs,he,hLaw,hPB,hPBc,?_,?_⟩
  · rw [hSigma]
    exact sourceBernoulli_ambient_ae_sigma_eq_sup_null P B hB
  · intro A
    rw [hSigma]
    exact sourceBernoulli_ambient_ae_event_iff P B A

 theorem sourceBernoulli_hasLaw_degenerate_ambient_ae_sigma {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (p : unitInterval)
    (hY : HasLaw Y (bernoulliMeasure (0 : ℝ) 1 p) P) (hp : p=0 ∨ p=1) :
    sourceAmbientAEEventSigma P (MeasurableSpace.comap Y inferInstance)=sourceNullGeneratedSigma P := by
  obtain ⟨B,hB,hObs,he,hLaw,hPB,hPBc,hSigma,hEvents⟩ := sourceBernoulli_hasLaw_original_ambient_ae_sigma p hY
  rw [hSigma]
  apply sup_eq_right.mpr
  apply MeasurableSpace.generateFrom_le
  intro A hA
  have hAB : A=B := mem_singleton_iff.mp hA
  subst A
  rcases hp with rfl|rfl
  · have hN : P Bᶜ=0 := by simpa using hPBc
    have hNc : MeasurableSet[sourceNullGeneratedSigma P] Bᶜ :=
      MeasurableSpace.measurableSet_generateFrom ⟨hB.compl,hN⟩
    simpa only [compl_compl] using hNc.compl
  · have hN : P B=0 := by simpa using hPB
    exact MeasurableSpace.measurableSet_generateFrom ⟨hB,hN⟩

 theorem sourceBernoulli_raw_boundary_ambient_ae_agrees :
    MeasurableSpace.comap bernoulliRawSigmaLawObservation inferInstance ≠
      MeasurableSpace.comap bernoulliRawSigmaIndicator inferInstance ∧
    sourceAmbientAEEventSigma bernoulliRawSigmaProbability
        (MeasurableSpace.comap bernoulliRawSigmaLawObservation inferInstance)=
      sourceAmbientAEEventSigma bernoulliRawSigmaProbability
        (MeasurableSpace.comap bernoulliRawSigmaIndicator inferInstance) :=
  ⟨bernoulliRawSigma_comap_ne,sourceAmbientAEEventSigma_comap_congr _ _ _ bernoulliRawSigma_coupled_ae⟩

end ProSto.Conditioning
