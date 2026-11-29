import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Source enlargement618–619: actual intersections of B/C events form a
pi-system generating B sup C. The event-integral extension is proved by the
printed monotone-class argument on the original measure. -/
open MeasureTheory Set Filter
noncomputable section
namespace ProSto.Conditioning

def sourceEnlargementRectangles {Ω : Type*} (B C : MeasurableSpace Ω) : Set (Set Ω) :=
  {A | ∃ D E, MeasurableSet[B] D ∧ MeasurableSet[C] E ∧ A=D ∩ E}

 theorem sourceEnlargementRectangles_univ {Ω : Type*} (B C : MeasurableSpace Ω) :
    Set.univ ∈ sourceEnlargementRectangles B C :=
  ⟨Set.univ,Set.univ,MeasurableSet.univ,MeasurableSet.univ,by simp⟩

 theorem sourceEnlargementRectangles_pi {Ω : Type*} (B C : MeasurableSpace Ω) :
    IsPiSystem (sourceEnlargementRectangles B C) := by
  rintro A ⟨D,E,hD,hE,rfl⟩ A' ⟨D',E',hD',hE',rfl⟩ hne
  refine ⟨D ∩ D',E ∩ E',hD.inter hD',hE.inter hE',?_⟩
  ext ω
  simp only [Set.mem_inter_iff]
  tauto

 theorem sourceEnlargementRectangles_generate {Ω : Type*} (B C : MeasurableSpace Ω) :
    MeasurableSpace.generateFrom (sourceEnlargementRectangles B C)=B ⊔ C := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨D,E,hD,hE,rfl⟩
    exact ((show B ≤ B ⊔ C from le_sup_left) D hD).inter
      ((show C ≤ B ⊔ C from le_sup_right) E hE)
  · apply sup_le
    · intro A hA
      apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨A,Set.univ,hA,MeasurableSet.univ,by simp⟩
    · intro A hA
      apply MeasurableSpace.measurableSet_generateFrom
      exact ⟨Set.univ,A,MeasurableSet.univ,hA,by simp⟩

 theorem sourceEnlargement_integral_monotone_class
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (B C : MeasurableSpace Ω) (hB : B ≤ mΩ) (hC : C ≤ mΩ)
    (X Y : Ω → ℝ) (hX : Integrable X P) (hY : Integrable Y P)
    (hbasic : ∀ A ∈ sourceEnlargementRectangles B C,
      (∫ ω in A, X ω ∂P)=(∫ ω in A, Y ω ∂P)) :
    ∀ A, MeasurableSet[B ⊔ C] A → (∫ ω in A, X ω ∂P)=(∫ ω in A, Y ω ∂P) := by
  letI : MeasurableSpace Ω := mΩ
  have hG : B ⊔ C ≤ mΩ := sup_le hB hC
  have hu : (∫ ω, X ω ∂P)=(∫ ω, Y ω ∂P) := by
    simpa using hbasic Set.univ (sourceEnlargementRectangles_univ B C)
  apply @MeasurableSpace.induction_on_inter Ω (B ⊔ C)
    (fun A _ => (∫ ω in A, X ω ∂P)=(∫ ω in A, Y ω ∂P))
    (sourceEnlargementRectangles B C) (sourceEnlargementRectangles_generate B C).symm
    (sourceEnlargementRectangles_pi B C)
  · simp
  · intro A hA
    exact hbasic A hA
  · intro A hA he
    rw [setIntegral_compl (hG A hA) hX,setIntegral_compl (hG A hA) hY,hu,he]
  · intro A hAd hAm he
    rw [integral_iUnion (fun n => hG _ (hAm n)) hAd hX.integrableOn,
      integral_iUnion (fun n => hG _ (hAm n)) hAd hY.integrableOn]
    exact tsum_congr he

end ProSto.Conditioning
