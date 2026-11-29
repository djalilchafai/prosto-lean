import ProSto.Poisson.BernoulliPoissonSourceFloorIntervals
import Mathlib.Algebra.BigOperators.Intervals

/-! Ordered observation grids partition the original Bernoulli trials.
This supplies the source's disjoint increments and cumulative reconstruction
without an increment-independence or telescoping assumption. -/
open scoped BigOperators
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Poisson

def sourceNatGridBlock {k : ℕ} (a : Fin (k+1) → ℕ) (i : Fin k) : Finset ℕ :=
  Finset.Ico (a i.castSucc) (a i.succ)

theorem sourceNatGridBlock_pairwiseDisjoint {k : ℕ} (a : Fin (k+1) → ℕ) (ha : Monotone a) :
    Pairwise (fun i j : Fin k => Disjoint (sourceNatGridBlock a i) (sourceNatGridBlock a j)) := by
  have ho {i j : Fin k} (hlt : i < j) :
      Disjoint (sourceNatGridBlock a i) (sourceNatGridBlock a j) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hab : a i.succ ≤ a j.castSucc := ha (by exact_mod_cast hlt)
    simp only [sourceNatGridBlock, Finset.mem_Ico] at hx hy
    omega
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact ho h
  · exact (ho h).symm

def sourceNatPrefixSum {k : ℕ} (v : Fin k → ℕ) (i : Fin k) : ℕ := ∑ j ∈ Finset.Iic i, v j

theorem sourceNatGridBlock_sum_prefix {k : ℕ} (a : Fin (k+1) → ℕ)
    (ha : Monotone a) (ha0 : a 0=0) (X : ℕ → ℕ) (i : Fin k) :
    sourceNatPrefixSum (fun j => ∑ l ∈ sourceNatGridBlock a j, X l) i =
      ∑ l ∈ Finset.range (a i.succ), X l := by
  have hstep (j : Fin k) : (∑ l ∈ sourceNatGridBlock a j, X l) +
      (∑ l ∈ Finset.range (a j.castSucc), X l) = ∑ l ∈ Finset.range (a j.succ), X l := by
    simpa only [sourceNatGridBlock, add_comm] using Finset.sum_range_add_sum_Ico X (ha (Fin.castSucc_le_succ j))
  cases k with
  | zero => exact Fin.elim0 i
  | succ k =>
  induction i using Fin.induction with
  | zero =>
    have hz : Finset.Iic (0 : Fin (k+1)) = {0} := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_singleton]
      exact ⟨fun hj => le_antisymm hj (Fin.zero_le j), fun hj => hj ▸ le_rfl⟩
    rw [sourceNatPrefixSum, hz, Finset.sum_singleton]
    simpa only [Fin.castSucc_zero, ha0, Finset.range_zero, Finset.sum_empty, add_zero] using hstep 0
  | succ i ih =>
    have hi : i.castSucc.succ = i.succ.castSucc := rfl
    have hIic : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert]
      constructor
      · intro hj
        by_cases h : j=i.succ
        · exact Or.inl h
        · right
          change j.val ≤ i.val
          have hjv : j.val ≤ i.val+1 := hj
          have hne : j.val ≠ i.val+1 := fun he => h (Fin.ext he)
          omega
      · rintro (rfl | h)
        · exact le_rfl
        · exact h.trans (Fin.castSucc_le_succ i)
    have hnot : i.succ ∉ Finset.Iic i.castSucc := by simp
    rw [sourceNatPrefixSum, hIic, Finset.sum_insert hnot]
    change (∑ l ∈ sourceNatGridBlock a i.succ, X l) +
      sourceNatPrefixSum (fun j => ∑ l ∈ sourceNatGridBlock a j, X l) i.castSucc = _
    rw [ih]
    simpa only [hi] using hstep i.succ

theorem sourceNatGrid_difference_prefix {k : ℕ} (a : Fin (k+1) → ℕ)
    (ha : Monotone a) (ha0 : a 0=0) (i : Fin k) :
    sourceNatPrefixSum (fun j => a j.succ-a j.castSucc) i = a i.succ := by
  simpa [sourceNatGridBlock] using sourceNatGridBlock_sum_prefix a ha ha0 (fun _ => 1) i

end ProSto.Poisson
