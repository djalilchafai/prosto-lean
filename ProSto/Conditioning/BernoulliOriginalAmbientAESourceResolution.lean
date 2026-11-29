import ProSto.Conditioning.BernoulliOriginalAmbientAESigma

/-! A law-only real observation need not have ANY raw single-event generated
sigma, not just the sigma of its displayed one-fiber. The actual accepted
nondegenerate original-space model supplies this stronger reading witness.
The true raw-binary and original-ambient AE companions remain distinct. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace ProSto.Conditioning

 theorem sourceBernoulli_lawOnly_not_any_raw_single_event (B : Set (Fin 5)) :
    MeasurableSpace.comap bernoulliRawSigmaLawObservation inferInstance ≠
      MeasurableSpace.generateFrom {B} := by
  intro hSigma
  have hSingle (k : Fin 5) : MeasurableSet[MeasurableSpace.generateFrom {B}] ({k} : Set (Fin 5)) := by
    rw [← hSigma]
    apply MeasurableSpace.measurableSet_comap.mpr
    refine ⟨{(k.val : ℝ)},measurableSet_singleton _,?_⟩
    ext ω
    fin_cases ω <;> fin_cases k <;> norm_num [bernoulliRawSigmaLawObservation]
  have hMiddle (k l : Fin 5) (hkl : k≠l) : ({k} : Set (Fin 5))=B ∨ ({k} : Set (Fin 5))=Bᶜ := by
    rcases measurableSet_generateFrom_singleton_iff.mp (hSingle k) with h|h|h|h
    · have hh := Set.ext_iff.mp h k
      simp at hh
    · exact Or.inl h
    · exact Or.inr h
    · have hh := Set.ext_iff.mp h l
      simp [hkl.symm] at hh
  have h0 := hMiddle 0 1 (by decide)
  have h1 := hMiddle 1 0 (by decide)
  rcases h0 with h0|h0 <;> rcases h1 with h1|h1
  · have hh := Set.ext_iff.mp (h0.trans h1.symm) 0
    norm_num at hh
  · have hB : (2 : Fin 5) ∉ B := by rw [← h0]; norm_num
    have hBc : (2 : Fin 5) ∉ Bᶜ := by rw [← h1]; norm_num
    exact hBc hB
  · have hB : (2 : Fin 5) ∉ B := by rw [← h1]; norm_num
    have hBc : (2 : Fin 5) ∉ Bᶜ := by rw [← h0]; norm_num
    exact hBc hB
  · have hh := Set.ext_iff.mp (h0.trans h1.symm) 0
    norm_num at hh

 theorem sourceBernoulli_lawOnly_original_model_not_four_event_sigma :
    HasLaw bernoulliRawSigmaLawObservation (bernoulliMeasure (0 : ℝ) 1 bernoulliRawSigmaHalf)
      bernoulliRawSigmaProbability ∧
    ¬ ∃ B : Set (Fin 5), MeasurableSpace.comap bernoulliRawSigmaLawObservation inferInstance=
      MeasurableSpace.generateFrom {B} :=
  ⟨bernoulliRawSigmaLawObservation_hasLaw,fun ⟨B,hB⟩ => sourceBernoulli_lawOnly_not_any_raw_single_event B hB⟩

end ProSto.Conditioning
