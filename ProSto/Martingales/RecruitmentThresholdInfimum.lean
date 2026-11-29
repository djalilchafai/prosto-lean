import ProSto.Martingales.RecruitmentThresholdFirstContact

/-! The finite first-record rule equals the source's extended infimum with
terminal truncation. The empty record set has infimum infinity. -/
noncomputable section
namespace ProSto.Martingales

def recruitmentRecordArrivalTimes {Ω : Type*} {N : ℕ} (Z : Fin N → Ω → ℝ)
    (m : ℕ) (ω : Ω) : Set (WithTop ℕ) :=
  {t | ∃ j : Fin N, t=(j.val+1 : ℕ) ∧ m≤j.val+1 ∧ recruitmentRelativeRank Z j ω=0}

theorem recruitment_threshold_stop_infimum {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (m : ℕ) (hN : 0<N) (ω : Ω) :
    ((recruitmentThresholdStop Z m ω+1 : ℕ) : WithTop ℕ)=
      min (N : WithTop ℕ) (sInf (recruitmentRecordArrivalTimes Z m ω)) := by
  classical
  let S := recruitmentThresholdStop Z m ω
  have hs : S≤N-1 := Nat.find_min' _ (Or.inl rfl)
  have hqual : recruitmentThresholdContact Z m S ω := Nat.find_spec
    (show ∃ n, recruitmentThresholdContact Z m n ω from ⟨N-1,Or.inl rfl⟩)
  apply le_antisymm
  · apply le_min
    · exact_mod_cast (show S+1≤N by omega)
    · apply le_sInf
      rintro t ⟨j,rfl,hm,hr⟩
      have hsj : S≤j.val := Nat.find_min' _ (Or.inr ⟨j.isLt,hm,hr⟩)
      exact_mod_cast (Nat.add_le_add_right hsj 1)
  · rcases hqual with he | ⟨hlt,hm,hr⟩
    · have hsn : S+1=N := by omega
      change min (N : WithTop ℕ) _ ≤ ((S+1 : ℕ) : WithTop ℕ)
      rw [hsn]
      exact min_le_left _ _
    · exact (min_le_right _ _).trans (sInf_le (show ((S+1 : ℕ) : WithTop ℕ) ∈
        recruitmentRecordArrivalTimes Z m ω from ⟨⟨S,hlt⟩,rfl,hm,hr⟩))

end ProSto.Martingales
