import ProSto.Martingales.RecruitmentActualSnellEnvelope
import ProSto.Martingales.RecruitmentThreshold

/-! The literal first-contact rule is rejection up to a deterministic
threshold, then acceptance of the first record, with terminal fallback. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

def recruitmentThresholdContact {Ω : Type*} {N : ℕ} (Z : Fin N → Ω → ℝ)
    (m n : ℕ) (ω : Ω) : Prop :=
  n=N-1 ∨ ∃ hn : n<N, m≤n+1 ∧ recruitmentRelativeRank Z ⟨n,hn⟩ ω=0

def recruitmentThresholdStop {Ω : Type*} {N : ℕ} (Z : Fin N → Ω → ℝ)
    (m : ℕ) (ω : Ω) : ℕ := by
  classical
  exact Nat.find (show ∃ n, recruitmentThresholdContact Z m n ω from ⟨N-1,Or.inl rfl⟩)

theorem recruitment_Snell_contact_before_terminal
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P)
    (m n : ℕ) (hthreshold : ∀ k : ℕ, 1≤k → k≤N →
      (recruitmentContinuation N k≤(k : ℝ)/N ↔ m≤k)) (hn : n<N-1) (ω : Ω) :
    snellBackwardValue P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N-1) n ω=
        recruitmentGain Z n ω ↔
      m≤n+1 ∧ recruitmentRelativeRank Z ⟨n,by omega⟩ ω=0 := by
  classical
  rw [recruitment_actual_Snell_envelope P μ Z hZ hl hi n (by omega),
    recruitmentExplicitSnell, dite_eq_left (by omega : n<N), recruitmentGain, dite_eq_left (by omega : n<N)]
  have hp := recruitmentContinuation_positive N (n+1) (by omega)
  have ht := hthreshold (n+1) (by omega) (by omega)
  push_cast at ht
  by_cases hr : recruitmentRelativeRank Z ⟨n,by omega⟩ ω=0
  · simpa only [recruitmentRankSnellValue, hr, Set.indicator_of_mem, mem_ofPred_eq,
      mul_one, max_eq_left_iff, and_true] using ht
  · simp [recruitmentRankSnellValue, hr, max_eq_right hp.le, ne_of_gt hp]

theorem recruitment_first_contact_is_threshold
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P)
    (m : ℕ) (hN : 0<N) (hthreshold : ∀ k : ℕ, 1≤k → k≤N →
      (recruitmentContinuation N k≤(k : ℝ)/N ↔ m≤k)) :
    snellFirstContactTime P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N-1)=
      recruitmentThresholdStop Z m := by
  classical
  funext ω
  let T := snellFirstContactTime P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N-1) ω
  let S := recruitmentThresholdStop Z m ω
  have hTle : T≤N-1 := Nat.find_min' _ (by
    rw [snellBackwardValue_eq_after P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N-1) (N-1) le_rfl])
  have hTc : snellBackwardValue P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N-1) T ω = recruitmentGain Z T ω := by
    dsimp only [T, snellFirstContactTime]
    exact Nat.find_spec (show ∃ n, snellBackwardValue P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N-1) n ω = recruitmentGain Z n ω from
      ⟨N-1, by rw [snellBackwardValue_eq_after P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N-1) (N-1) le_rfl]⟩)
  have hSle : S≤N-1 := Nat.find_min' _ (Or.inl rfl)
  have hSc : recruitmentThresholdContact Z m S ω := Nat.find_spec
    (show ∃ n, recruitmentThresholdContact Z m n ω from ⟨N-1,Or.inl rfl⟩)
  have hTqual : recruitmentThresholdContact Z m T ω := by
    by_cases ht : T=N-1
    · exact Or.inl ht
    · have ht' : T<N-1 := by omega
      exact Or.inr ⟨by omega, (recruitment_Snell_contact_before_terminal P μ Z hZ hl hi m T hthreshold ht' ω).mp hTc⟩
  have hScontact : snellBackwardValue P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N-1) S ω = recruitmentGain Z S ω := by
    rcases hSc with hs | ⟨hs,hm,hr⟩
    · rw [hs, snellBackwardValue_eq_after P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N-1) (N-1) le_rfl]
    · by_cases hse : S=N-1
      · rw [hse, snellBackwardValue_eq_after P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N-1) (N-1) le_rfl]
      · exact (recruitment_Snell_contact_before_terminal P μ Z hZ hl hi m S hthreshold (by omega) ω).mpr ⟨hm,hr⟩
  exact Nat.le_antisymm (Nat.find_min' _ hScontact) (Nat.find_min' _ hTqual)

end ProSto.Martingales
