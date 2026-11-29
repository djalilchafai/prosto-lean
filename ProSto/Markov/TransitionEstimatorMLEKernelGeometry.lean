import Mathlib

/-! The optimization domain in ch-markov.tex:2872–2874: all transition
kernels form a convex set; for finite state spaces that set is compact.
Real row probabilities are specified by their actual sum, not by a supplied
compactness or probability-simplex contract. -/
open Set
open scoped BigOperators
noncomputable section
namespace ProSto.Markov

def transitionMLERealKernels (E : Type*) : Set (E → E → ℝ) :=
  {K | (∀ x y, 0 ≤ K x y) ∧ ∀ x, HasSum (K x) 1}

theorem transitionMLERealKernels_convex (E : Type*) :
    Convex ℝ (transitionMLERealKernels E) := by
  intro K hK L hL a b ha hb hab
  constructor
  · intro x y
    exact add_nonneg (mul_nonneg ha (hK.1 x y)) (mul_nonneg hb (hL.1 x y))
  · intro x
    change HasSum (fun y => a * K x y + b * L x y) 1
    have h := ((hK.2 x).mul_left a).add ((hL.2 x).mul_left b)
    convert! h using 1
    simp only [mul_one, hab]

theorem transitionMLERealKernels_compact (E : Type*) [Fintype E] :
    IsCompact (transitionMLERealKernels E) := by
  have heq : transitionMLERealKernels E = {K | ∀ x, K x ∈ stdSimplex ℝ E} := by
    ext K
    constructor
    · intro h x
      exact ⟨h.1 x, ((h.2 x).unique (hasSum_fintype (K x))).symm⟩
    · intro h
      refine ⟨fun x y => (h x).1 y, fun x => ?_⟩
      simpa only [(h x).2] using hasSum_fintype (K x)
  rw [heq]
  exact isCompact_pi_infinite (fun _ => isCompact_stdSimplex ℝ E)

end ProSto.Markov
