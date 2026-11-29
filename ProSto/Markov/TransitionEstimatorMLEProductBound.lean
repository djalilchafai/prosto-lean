import Mathlib

/-! Elementary finite product bound used to maximize actual likelihoods.
Only nonnegative probabilities are required; a zero likelihood is handled
before taking real logarithms. -/
open scoped BigOperators
noncomputable section
namespace ProSto.Markov

theorem transitionMLE_prod_le_one_of_sum_le_card
    {I : Type*} (s : Finset I) (z : I → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ z i) (hs : ∑ i ∈ s, z i ≤ (s.card : ℝ)) :
    ∏ i ∈ s, z i ≤ 1 := by
  by_cases hzero : ∃ i ∈ s, z i = 0
  · obtain ⟨i,hi,hzi⟩ := hzero
    rw [Finset.prod_eq_zero hi hzi]
    norm_num
  · have hpos (i : I) (hi : i ∈ s) : 0 < z i :=
      lt_of_le_of_ne (hz i hi) (by intro h; exact hzero ⟨i,hi,h.symm⟩)
    have hp : 0 < ∏ i ∈ s, z i := Finset.prod_pos (fun i hi => hpos i hi)
    apply (Real.log_nonpos_iff hp.le).mp
    rw [Real.log_prod (fun i hi => (hpos i hi).ne')]
    calc
      ∑ i ∈ s, Real.log (z i) ≤ ∑ i ∈ s, (z i - 1) :=
        Finset.sum_le_sum (fun i hi => Real.log_le_sub_one_of_pos (hpos i hi))
      _ ≤ 0 := by simpa [Finset.sum_sub_distrib] using sub_nonpos.mpr hs

end ProSto.Markov
