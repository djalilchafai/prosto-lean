import ProSto.Basics.StableLevyFiniteIncrementLaws
import Mathlib.Algebra.BigOperators.Intervals

/-! Actual cumulative finite increment vectors and exact block/telescoping
identities. No strictness of the observation schedule is needed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyCumulativeIndices {k : ℕ} (j : Fin (k+1)) : Finset (Fin k) :=
  Finset.univ.filter (fun i => i.val < j.val)

def stableLevyCumulativeVector {k : ℕ} (z : Fin k → ℝ) (j : Fin (k+1)) : ℝ :=
  ∑ i ∈ stableLevyCumulativeIndices j, z i

def stableLevyBlockIndices {k : ℕ} (a b : Fin (k+1)) : Finset (Fin k) :=
  Finset.univ.filter (fun i => a.val ≤ i.val ∧ i.val < b.val)

theorem stableLevyCumulativeVector_continuous (k : ℕ) : Continuous (@stableLevyCumulativeVector k) := by
  apply continuous_pi
  intro j
  exact continuous_finset_sum _ (fun i _ => continuous_apply i)

theorem stableLevyCumulativeVector_zero {k : ℕ} (z : Fin k → ℝ) :
    stableLevyCumulativeVector z 0 = 0 := by
  simp [stableLevyCumulativeVector,stableLevyCumulativeIndices]

theorem stableLevyCumulativeVector_succ {k : ℕ} (z : Fin k → ℝ) (j : Fin k) :
    stableLevyCumulativeVector z j.succ = z j+stableLevyCumulativeVector z j.castSucc := by
  have he : stableLevyCumulativeIndices j.succ = insert j (stableLevyCumulativeIndices j.castSucc) := by
    ext i
    simp only [stableLevyCumulativeIndices,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_insert,Fin.val_succ,Fin.val_castSucc,Fin.ext_iff]
    omega
  have hn : j ∉ stableLevyCumulativeIndices j.castSucc := by simp [stableLevyCumulativeIndices]
  rw [stableLevyCumulativeVector,he,Finset.sum_insert hn]
  rfl

theorem stableLevyCumulativeVector_telescope {k : ℕ} (u : Fin (k+1) → ℝ) (j : Fin (k+1)) :
    stableLevyCumulativeVector (fun i => u i.succ-u i.castSucc) j = u j-u 0 := by
  induction j using Fin.induction with
  | zero => rw [stableLevyCumulativeVector_zero,sub_self]
  | succ j ih =>
      rw [stableLevyCumulativeVector_succ,ih]
      ring

theorem stableLevy_block_sum_eq_sub {k : ℕ} (z : Fin k → ℝ) (a b : Fin (k+1)) (hab : a ≤ b) :
    (∑ i ∈ stableLevyBlockIndices a b, z i) =
      stableLevyCumulativeVector z b-stableLevyCumulativeVector z a := by
  have he : stableLevyBlockIndices a b = stableLevyCumulativeIndices b \ stableLevyCumulativeIndices a := by
    ext i
    simp only [stableLevyBlockIndices,stableLevyCumulativeIndices,Finset.mem_filter,
      Finset.mem_univ,true_and,Finset.mem_sdiff]
    omega
  have hs : stableLevyCumulativeIndices a ⊆ stableLevyCumulativeIndices b := by
    intro i hi
    simp only [stableLevyCumulativeIndices,Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
    exact lt_of_lt_of_le hi hab
  rw [he]
  apply eq_sub_iff_add_eq.mpr
  exact Finset.sum_sdiff hs

theorem stableLevy_block_gap_sum {k : ℕ} (u : Fin (k+1) → ℝ≥0) (hu : Monotone u)
    (a b : Fin (k+1)) (hab : a ≤ b) :
    (∑ i ∈ stableLevyBlockIndices a b, (u i.succ-u i.castSucc)) = u b-u a := by
  have hstep (i : Fin k) : u i.castSucc ≤ u i.succ := hu (by exact_mod_cast Nat.le_succ i.val)
  apply NNReal.eq
  simp only [NNReal.coe_sum,NNReal.coe_sub (hstep _),NNReal.coe_sub (hu hab)]
  rw [stableLevy_block_sum_eq_sub _ a b hab,
    stableLevyCumulativeVector_telescope (fun j => (u j : ℝ)) b,
    stableLevyCumulativeVector_telescope (fun j => (u j : ℝ)) a]
  ring

end ProSto.Basics
