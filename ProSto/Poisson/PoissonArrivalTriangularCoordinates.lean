import ProSto.Poisson.PoissonArrivalTriangularMap
import ProSto.Poisson.SourcePoissonCountingMap
import Mathlib.Order.Fin.Basic

/-! Source `stato` (i): the inverse triangular coordinates are precisely
successive interarrival differences; strict positivity is equivalent to the
printed strict arrival ordering. -/
open MeasureTheory Finset
noncomputable section
namespace ProSto.Poisson

theorem poissonArrivalTriangularEquiv_zero (n : ℕ) (w : Fin (n+1) → ℝ) :
    poissonArrivalTriangularEquiv (n+1) w 0 = w 0 := by
  rw [poissonArrivalTriangularEquiv_apply]
  simp only [Fin.le_zero_iff]
  simp

theorem poissonArrivalTriangularEquiv_difference (n : ℕ) (w : Fin (n+1) → ℝ) (i : Fin n) :
    poissonArrivalTriangularEquiv (n+1) w i.succ -
      poissonArrivalTriangularEquiv (n+1) w i.castSucc = w i.succ := by
  classical
  rw [poissonArrivalTriangularEquiv_apply, poissonArrivalTriangularEquiv_apply,
    ← Finset.sum_sub_distrib]
  have he (j : Fin (n+1)) :
      (if j ≤ i.succ then w j else 0) - (if j ≤ i.castSucc then w j else 0) =
        if j = i.succ then w i.succ else 0 := by
    by_cases hj : j = i.succ
    · subst j
      have hnot : ¬ i.succ ≤ i.castSucc := by change ¬ i.val+1 ≤ i.val; omega
      simp [hnot]
    · have hval : j.val ≠ i.val+1 := by intro h; exact hj (Fin.ext h)
      have hle : j ≤ i.succ ↔ j ≤ i.castSucc := by
        change j.val ≤ i.val+1 ↔ j.val ≤ i.val
        omega
      simp only [hle, hj, ↓reduceIte, sub_self]
  simp_rw [he]
  simp

theorem poissonArrivalTriangularEquiv_positive_iff (n : ℕ) (w : Fin (n+1) → ℝ) :
    (∀ i, 0 < w i) ↔
      0 < poissonArrivalTriangularEquiv (n+1) w 0 ∧
        StrictMono (poissonArrivalTriangularEquiv (n+1) w) := by
  constructor
  · intro hp
    refine ⟨by simpa only [poissonArrivalTriangularEquiv_zero] using hp 0, ?_⟩
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hd := poissonArrivalTriangularEquiv_difference n w i
    have hpos := hp i.succ
    linarith
  · rintro ⟨h0, hs⟩ i
    induction i using Fin.cases with
    | zero => simpa only [poissonArrivalTriangularEquiv_zero] using h0
    | succ i =>
      have hlt := Fin.strictMono_iff_lt_succ.mp hs i
      have hd := poissonArrivalTriangularEquiv_difference n w i
      linarith

/-- The inverse coordinates are positive exactly on the source ordered-arrival cone. -/
theorem poissonArrivalTriangularInverse_positive_iff (n : ℕ) (t : Fin (n+1) → ℝ) :
    (∀ i, 0 < (poissonArrivalTriangularEquiv (n+1)).symm t i) ↔
      0 < t 0 ∧ StrictMono t := by
  have h := poissonArrivalTriangularEquiv_positive_iff n ((poissonArrivalTriangularEquiv (n+1)).symm t)
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h

/-- The sum of inverse waits is the last arrival, giving the source exponent. -/
theorem poissonArrivalTriangularInverse_sum (n : ℕ) (t : Fin (n+1) → ℝ) :
    (∑ i, (poissonArrivalTriangularEquiv (n+1)).symm t i) = t (Fin.last n) := by
  have h := poissonArrivalTriangularEquiv_apply (n+1)
    ((poissonArrivalTriangularEquiv (n+1)).symm t) (Fin.last n)
  simpa only [ContinuousLinearEquiv.apply_symm_apply, Fin.le_last, ↓reduceIte] using h.symm

/-- On original waiting coordinates the map is exactly the source arrival vector. -/
theorem poissonArrivalTriangularEquiv_actual_prefix (m : ℕ) (w : ℕ → ℝ) (i : Fin m) :
    poissonArrivalTriangularEquiv m (fun j => w j.val) i = sourcePoissonArrival w (i.val+1) := by
  classical
  rw [poissonArrivalTriangularEquiv_apply]
  change (∑ j : Fin m, (fun k : ℕ => if k ≤ i.val then w k else 0) j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k ≤ i.val then w k else 0) m]
  have hsub : Finset.range (i.val+1) ⊆ Finset.range m := by
    intro j hj
    exact mem_range.mpr (lt_of_lt_of_le (mem_range.mp hj) (Nat.succ_le_of_lt i.isLt))
  calc
    (∑ j ∈ range m, if j ≤ i.val then w j else 0) =
        ∑ j ∈ range (i.val+1), if j ≤ i.val then w j else 0 := by
      symm
      apply Finset.sum_subset hsub
      intro j hj hnot
      simp only [mem_range, not_lt] at hnot
      simp [show ¬ j ≤ i.val by omega]
    _ = sourcePoissonArrival w (i.val+1) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [show j ≤ i.val by have := mem_range.mp hj; omega]

end ProSto.Poisson
