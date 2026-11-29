import ProSto.Conditioning.SourceConditionalEnlargementNullSigma

/-! Event equivalence modulo original ambient null events. The hull consists
ONLY of original ambient measurable events, so it is a sub-sigma-algebra of
the original space and does not adjoin nonambient subsets of null events. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped symmDiff
noncomputable section
namespace ProSto.Conditioning

 def sourceAmbientAEEventEquivalent {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (A B : Set Ω) : Prop := ∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ B

 def sourceAmbientAEEventSigma {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet[mΩ] A ∧
    ∃ B, MeasurableSet[m] B ∧ sourceAmbientAEEventEquivalent (mΩ:=mΩ) P A B
  measurableSet_empty := ⟨@MeasurableSet.empty Ω mΩ,∅,@MeasurableSet.empty Ω m,Eventually.of_forall (fun _ => Iff.rfl)⟩
  measurableSet_compl := by
    rintro A ⟨hA,B,hB,he⟩
    refine ⟨hA.compl,Bᶜ,hB.compl,?_⟩
    exact he.mono (fun _ h => not_congr h)
  measurableSet_iUnion := by
    classical
    intro A hA
    choose B hB he using fun n => (hA n).2
    refine ⟨MeasurableSet.iUnion (fun n => (hA n).1),⋃ n, B n,MeasurableSet.iUnion hB,?_⟩
    filter_upwards [ae_all_iff.mpr he] with ω hω
    simpa only [mem_iUnion] using exists_congr (fun n => hω n)

 theorem sourceAmbientAEEventSigma_measurableSet_iff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) (A : Set Ω) :
    MeasurableSet[sourceAmbientAEEventSigma (mΩ:=mΩ) P m] A ↔
      MeasurableSet[mΩ] A ∧ ∃ B, MeasurableSet[m] B ∧ sourceAmbientAEEventEquivalent (mΩ:=mΩ) P A B := Iff.rfl

 theorem sourceAmbientAEEventSigma_le_ambient {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) : sourceAmbientAEEventSigma (mΩ:=mΩ) P m ≤ mΩ := fun _ h => h.1

 theorem sourceAmbientAEEventSigma_contains {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) (hm : m≤mΩ) : m≤sourceAmbientAEEventSigma (mΩ:=mΩ) P m := by
  intro A hA
  exact ⟨hm A hA,A,hA,Eventually.of_forall (fun _ => Iff.rfl)⟩

 theorem sourceAmbientAEEventSigma_comap_congr {Ω β : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace β]
    (P : Measure Ω) (Y Z : Ω → β) (he : Y =ᵐ[P] Z) :
    sourceAmbientAEEventSigma (mΩ:=mΩ) P (MeasurableSpace.comap Y inferInstance)=
      sourceAmbientAEEventSigma (mΩ:=mΩ) P (MeasurableSpace.comap Z inferInstance) := by
  have hle (Y Z : Ω → β) (he : Y =ᵐ[P] Z) :
      sourceAmbientAEEventSigma (mΩ:=mΩ) P (MeasurableSpace.comap Y inferInstance) ≤
        sourceAmbientAEEventSigma (mΩ:=mΩ) P (MeasurableSpace.comap Z inferInstance) := by
    rintro A ⟨hA,B,hB,hAB⟩
    obtain ⟨S,hS,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    refine ⟨hA,Z ⁻¹' S,MeasurableSpace.measurableSet_comap.mpr ⟨S,hS,rfl⟩,?_⟩
    filter_upwards [hAB,he] with ω hω hyz
    exact hω.trans (by simp only [mem_preimage,hyz])
  exact le_antisymm (hle Y Z he) (hle Z Y he.symm)

 theorem sourceAmbientAEEventSigma_eq_sup_null {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (m : MeasurableSpace Ω) (hm : m≤mΩ) :
    sourceAmbientAEEventSigma (mΩ:=mΩ) P m=m ⊔ sourceNullGeneratedSigma (mΩ:=mΩ) P := by
  letI : MeasurableSpace Ω := mΩ
  apply le_antisymm
  · rintro A ⟨hA,B,hB,he⟩
    have hBambient : MeasurableSet[mΩ] B := hm B hB
    have hD : MeasurableSet[mΩ] (A ∆ B) := hA.symmDiff hBambient
    have hDnull : P (A ∆ B)=0 := by
      have heSet : A ∆ B={ω | ¬ (ω ∈ A ↔ ω ∈ B)} := by
        ext ω
        simp only [mem_symmDiff,mem_ofPred_eq]
        tauto
      rw [heSet]
      exact ae_iff.mp he
    have hDnullSigma : MeasurableSet[sourceNullGeneratedSigma (mΩ:=mΩ) P] (A ∆ B) :=
      MeasurableSpace.measurableSet_generateFrom ⟨hD,hDnull⟩
    have hBjoin : MeasurableSet[m ⊔ sourceNullGeneratedSigma (mΩ:=mΩ) P] B :=
      (show m ≤ m ⊔ sourceNullGeneratedSigma (mΩ:=mΩ) P from le_sup_left) B hB
    have hDjoin : MeasurableSet[m ⊔ sourceNullGeneratedSigma (mΩ:=mΩ) P] (A ∆ B) :=
      (show sourceNullGeneratedSigma (mΩ:=mΩ) P ≤ m ⊔ sourceNullGeneratedSigma (mΩ:=mΩ) P from le_sup_right) _ hDnullSigma
    have heSet : B ∆ (A ∆ B)=A := by
      ext ω
      simp only [mem_symmDiff]
      tauto
    exact heSet ▸ hBjoin.symmDiff hDjoin
  · apply sup_le (sourceAmbientAEEventSigma_contains P m hm)
    apply MeasurableSpace.generateFrom_le
    rintro A ⟨hA,hNull⟩
    refine ⟨hA,∅,@MeasurableSet.empty Ω m,?_⟩
    apply ae_iff.mpr
    convert hNull using 1
    congr 1 <;> ext ω <;> simp

 theorem sourceAmbientAEEventSigma_bot {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) : sourceAmbientAEEventSigma P ⊥=sourceNullGeneratedSigma P := by
  simpa only [bot_sup_eq] using sourceAmbientAEEventSigma_eq_sup_null P ⊥ bot_le

end ProSto.Conditioning
