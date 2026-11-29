import ProSto.Martingales.RecruitmentContinuationHarmonic

/-! The printed finite harmonic success probability, without an asymptotic
claim about the later unnumbered prose. -/
open scoped BigOperators
noncomputable section
namespace ProSto.Martingales

def recruitmentSuccessFormula (N m : ℕ) : ℝ :=
  ((m-1 : ℕ) : ℝ)/N * ∑ n ∈ Finset.Icc m N, (1 : ℝ)/((n-1 : ℕ) : ℝ)

theorem recruitment_harmonic_reindex (N m : ℕ) (hm : 2≤m) :
    (∑ j ∈ Finset.Ico (m-1) N, (1 : ℝ)/j)=
      ∑ n ∈ Finset.Icc m N, (1 : ℝ)/((n-1 : ℕ) : ℝ) := by
  apply Finset.sum_bij (fun j _ => j+1)
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro i hi j hj he
    omega
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    refine ⟨n-1, ?_, by omega⟩
    simp only [Finset.mem_Ico]
    omega
  · intro j _
    simp

theorem recruitment_continuation_success_formula
    (N m : ℕ) (hm : 2≤m) (hmN : m≤N)
    (hthreshold : ∀ n : ℕ, 1≤n → n≤N →
      (recruitmentContinuation N n≤(n : ℝ)/N ↔ m≤n)) :
    recruitmentContinuation N 1=recruitmentSuccessFormula N m := by
  rw [recruitmentContinuation_before_threshold N m hm hmN hthreshold 1 le_rfl (by omega),
    recruitmentContinuation_above_threshold N m hm hmN hthreshold (m-1) le_rfl (by omega),
    recruitmentSuccessFormula, recruitment_harmonic_reindex N m hm]

end ProSto.Martingales
