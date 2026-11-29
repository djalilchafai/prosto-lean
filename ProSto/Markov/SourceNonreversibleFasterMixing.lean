import ProSto.Markov.KernelIteratesAndPaths
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-! A finite example for the possibility of faster nonreversible sampling. -/
noncomputable section
namespace ProSto.Markov

theorem nonreversible_chain_can_reach_equilibrium_earlier :
    ∃ K R : Fin 3 → Fin 3 → ℝ,
      (∀ x y, 0 < K x y ∧ 0 < R x y) ∧ (∀ x, ∑' y, K x y = 1 ∧ ∑' y, R x y = 1) ∧
      (∀ y, (∑' x, (1/3 : ℝ) * K x y) = 1/3 ∧ (∑' x, (1/3 : ℝ) * R x y) = 1/3) ∧
      (∃ x y, (1/3 : ℝ)*K x y ≠ (1/3)*K y x) ∧ (∀ x y, (1/3 : ℝ)*R x y = (1/3)*R y x) ∧
      (∀ n, 2 ≤ n → ∀ x y, realKernelPower K n x y = 1/3) ∧
      realKernelPower R 2 0 0 ≠ 1/3 := by
  let K := fun x y : Fin 3 => if x = 0 then (if y = 2 then (2/12 : ℝ) else 5/12)
    else if x = 1 then (if y = 2 then 6/12 else 3/12) else 4/12
  let R := fun x y : Fin 3 => if x = y then (2/3 : ℝ) else 1/6
  have stationary (y : Fin 3) : (∑' x, (1/3 : ℝ) * K x y) = 1/3 ∧ (∑' x, (1/3 : ℝ) * R x y) = 1/3 := by
    fin_cases y <;> norm_num [K,R,tsum_fintype,Fin.sum_univ_three]
  refine ⟨K,R,?_,?_,stationary,⟨0,1,by norm_num [K]⟩,?_,?_,?_⟩
  · intro x y; fin_cases x <;> fin_cases y <;> norm_num [K,R]
  · intro x;fin_cases x <;> norm_num [K,R,tsum_fintype,Fin.sum_univ_three]
  · intro x y;simp [R,eq_comm]
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro x y; fin_cases x <;> fin_cases y <;>
        norm_num [realKernelPower,realKernelComp,tsum_fintype,Fin.sum_univ_three,K]
    | succ n hn ih =>
      intro x y
      simpa only [realKernelPower,realKernelComp,ih] using (stationary y).1
  · norm_num [realKernelPower,realKernelComp,tsum_fintype,Fin.sum_univ_three,R]
end ProSto.Markov
