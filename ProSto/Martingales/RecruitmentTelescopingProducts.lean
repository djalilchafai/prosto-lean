import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Finite products in the recruitment proof, with all denominators positive. -/
open scoped BigOperators
namespace ProSto.Martingales

theorem recruitment_survival_product (m N : ℕ) (hm : 0<m) (hmN : m≤N) :
    (∏ j ∈ Finset.range N, if m≤j then (j : ℝ)/(j+1) else 1) = (m : ℝ)/N := by
  induction N, hmN using Nat.le_induction with
  | base =>
    have hp : (∏ j ∈ Finset.range m, if m≤j then (j : ℝ)/(j+1) else 1)=1 :=
      Finset.prod_eq_one (fun j hj => ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hj)))
    rw [hp, div_self (by exact_mod_cast (Nat.ne_of_gt hm))]
  | succ N hmN ih =>
    rw [Finset.prod_range_succ, ih, ite_eq_left hmN]
    have hN : (N : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (hm.trans_le hmN))
    push_cast
    field_simp

end ProSto.Martingales
