import ProSto.Brownian.QuadraticStochasticSumAlgebra

/-! The three successive finite algebraic rearrangements printed in the
English Itô example, before invoking any stochastic convergence theorem. -/

open scoped BigOperators
namespace ProSto.Brownian

theorem source_quadratic_left_sum_rearrangement (x : ℕ → ℝ) (n : ℕ) :
    let L := quadraticStochasticLeftSum x n
    let A := ∑ i ∈ Finset.range n,
      ((x (i+1))^2 - (x i)^2 - (x (i+1))^2 + x i*x (i+1))
    let C := ∑ i ∈ Finset.range n,
      ((x (i+1))^2 - (x i)^2 - x (i+1)*(x (i+1)-x i))
    let S := ∑ i ∈ Finset.range n, ((x (i+1))^2 - (x i)^2)
    let V := ∑ i ∈ Finset.range n, (x (i+1)-x i)^2
    L = A ∧ A = C ∧ C = S-L-V ∧ S = (x n)^2-(x 0)^2 := by
  dsimp only [quadraticStochasticLeftSum]
  refine ⟨Finset.sum_congr rfl (fun i _ => by ring),
    Finset.sum_congr rfl (fun i _ => by ring),?_,?_⟩
  · rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

end ProSto.Brownian
