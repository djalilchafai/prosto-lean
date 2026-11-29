import ProSto.Martingales.RecruitmentDeterministicContinuation

/-! The deterministic threshold obtained from increasing immediate record
rewards and decreasing continuation values. -/
noncomputable section
namespace ProSto.Martingales

theorem recruitment_threshold_exists (N : ℕ) (hN : 3≤N) :
    ∃ m : ℕ, 2≤m ∧ m≤N ∧ ∀ n : ℕ, 1≤n → n≤N →
      ((n : ℝ)/N ≥ recruitmentContinuation N n ↔ m≤n) := by
  have hex : ∃ n : ℕ, 1≤n ∧ n≤N ∧ recruitmentContinuation N n≤(n : ℝ)/N := by
    refine ⟨N,by omega,le_rfl,?_⟩
    rw [recruitmentContinuation_eq_after N N le_rfl]
    positivity
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  have hm1 : m≠1 := by
    intro he
    have ha := hm.2.2
    change recruitmentContinuation N m≤(m : ℝ)/N at ha
    rw [he] at ha
    exact (not_le_of_gt (recruitmentContinuation_reject_first N hN)) (by simpa using ha)
  refine ⟨m,by have hh : 1≤m := hm.1; omega,hm.2.1,?_⟩
  intro n hn hnN
  constructor
  · intro ha
    exact Nat.find_min' hex ⟨hn,hnN,ha⟩
  · intro hmn
    exact (recruitmentContinuation_antitone N hmn).trans (hm.2.2.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hmn) (Nat.cast_nonneg N)))

end ProSto.Martingales
