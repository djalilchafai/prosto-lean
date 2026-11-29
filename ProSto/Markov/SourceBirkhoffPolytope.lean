import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.Topology

/-! The polytope of finite doubly stochastic matrices in the entrywise real matrix topology. -/
open Set Matrix
namespace ProSto.Markov

theorem doubly_stochastic_permutation_polytope (d : ℕ) :
    let D := (doublyStochastic ℝ (Fin d) : Set (Matrix (Fin d) (Fin d) ℝ))
    let V := Set.range (fun σ : Equiv.Perm (Fin d) => σ.permMatrix ℝ)
    (∀ M, M∈D ↔ (∀ i j, 0≤M i j) ∧ (∀ i,∑ j,M i j=1) ∧ (∀ j,∑ i,M i j=1)) ∧
      V.Finite ∧ D=convexHull ℝ V ∧ Convex ℝ D ∧ IsCompact D ∧ D.extremePoints ℝ=V := by
  intro D V
  have finite : V.Finite := Set.finite_range _
  have hull : D=convexHull ℝ V := doublyStochastic_eq_convexHull_permMatrix
  exact ⟨fun _ => mem_doublyStochastic_iff_sum, finite, hull, convex_doublyStochastic,
    hull ▸ finite.isCompact_convexHull ℝ, extremePoints_doublyStochastic⟩

end ProSto.Markov
