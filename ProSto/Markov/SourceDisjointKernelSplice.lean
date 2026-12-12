import ProSto.Markov.NaturalPositivePaths
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! Redirecting part of a transition from one component of a disjoint
union to the other, in the Markov chapter at lines 1033–1056. -/

open scoped ENNReal
namespace ProSto.Markov

variable {E F : Type*} [DecidableEq E] [DecidableEq F]

/-- Only the selected edge in the first component is split. All transitions
from the second component stay there and follow its original kernel. -/
noncomputable def disjointKernelSplice (P : E → E → ℝ≥0∞) (Q : F → F → ℝ≥0∞)
    (x y : E) (z : F) (ε : ℝ≥0∞) : E ⊕ F → E ⊕ F → ℝ≥0∞
  | .inl a, .inl b => if a = x ∧ b = y then (1-ε) * P x y else P a b
  | .inl a, .inr b => if a = x ∧ b = z then ε * P x y else 0
  | .inr _, .inl _ => 0
  | .inr a, .inr b => Q a b

/-- Every entry of the five-case source matrix, covering both types of
off-component pair and permitting x=y in the first component. -/
theorem disjointKernelSplice_entries (P : E → E → ℝ≥0∞) (Q : F → F → ℝ≥0∞)
    (x y : E) (z : F) (ε : ℝ≥0∞) :
    let R := disjointKernelSplice P Q x y z ε
    (∀ a b, (a,b) ≠ (x,y) → R (.inl a) (.inl b) = P a b) ∧
    R (.inl x) (.inl y) = (1-ε) * P x y ∧
    R (.inl x) (.inr z) = ε * P x y ∧
    (∀ a b, R (.inr a) (.inr b) = Q a b) ∧
    (∀ a b, (a,b) ≠ (x,z) → R (.inl a) (.inr b) = 0) ∧
    ∀ a b, R (.inr a) (.inl b) = 0 := by
  dsimp only
  refine ⟨?_, by simp [disjointKernelSplice], by simp [disjointKernelSplice], fun _ _ => rfl, ?_, fun _ _ => rfl⟩
  all_goals
    intro a b hab
    simp only [disjointKernelSplice]
    apply ite_eq_right
    intro h
    exact hab (Prod.ext h.1 h.2)

/-- The retained and transferred masses add up to the entire original edge. -/
theorem disjointKernelSplice_split_mass (P : E → E → ℝ≥0∞) (Q : F → F → ℝ≥0∞)
    (x y : E) (z : F) (ε : ℝ≥0∞) (hε : ε ≤ 1) :
    let R := disjointKernelSplice P Q x y z ε
    R (.inl x) (.inl y) + R (.inl x) (.inr z) = P x y := by
  simp [disjointKernelSplice, ← add_mul, tsub_add_cancel_of_le hε]

/-- Every row sums to one, including the row whose mass is split between
the two parts of the disjoint union. -/
theorem disjointKernelSplice_stochastic (P : E → E → ℝ≥0∞) (Q : F → F → ℝ≥0∞)
    (hP : ∀ a, ∑' b, P a b = 1) (hQ : ∀ a, ∑' b, Q a b = 1)
    (x y : E) (z : F) (ε : ℝ≥0∞) (hε : ε ≤ 1) (a : E ⊕ F) :
    ∑' b, disjointKernelSplice P Q x y z ε a b = 1 := by
  let R := disjointKernelSplice P Q x y z ε
  change (∑' b, R a b) = 1
  rw [Summable.tsum_sum (f := R a) CompleteLattice.summable CompleteLattice.summable]
  rcases a with a | a
  · by_cases ha : a = x
    · subst a
      have first : (∑' b, R (.inl x) (.inl b)) = R (.inl x) (.inl y) +
          ∑' b, if b = y then 0 else R (.inl x) (.inl b) := CompleteLattice.summable.tsum_eq_add_tsum_ite' y
      have rest : (∑' b, if b = y then 0 else R (.inl x) (.inl b)) =
          ∑' b, if b = y then 0 else P x b := by
        apply tsum_congr
        intro b
        by_cases hb : b = y <;> simp [hb, R, disjointKernelSplice]
      have cross : (∑' b, R (.inl x) (.inr b)) = R (.inl x) (.inr z) := by
        simp [R, disjointKernelSplice]
      have combine : R (.inl x) (.inl y) + R (.inl x) (.inr z) = P x y :=
        disjointKernelSplice_split_mass P Q x y z ε hε
      rw [first, rest, cross, add_right_comm, combine]
      exact (CompleteLattice.summable.tsum_eq_add_tsum_ite' (f := P x) y).symm.trans (hP x)
    · simpa [R, disjointKernelSplice, ha] using hP a
  · simpa [R, disjointKernelSplice] using hQ a

/-- Under the exact source hypotheses the normalized kernel has a positive
one-step edge from x to z and retains a positive edge from x to y. -/
theorem disjointKernelSplice_source (P : E → E → ℝ≥0∞) (Q : F → F → ℝ≥0∞)
    (hP : ∀ a, ∑' b, P a b = 1) (hQ : ∀ a, ∑' b, Q a b = 1)
    (x y : E) (z : F) (hp : 0 < P x y) (ε : ℝ≥0∞) (h0 : 0 < ε) (h1 : ε < 1) :
    let R := disjointKernelSplice P Q x y z ε
    (∀ a, ∑' b, R a b = 1) ∧ 0 < R (.inl x) (.inl y) ∧
    0 < R (.inl x) (.inr z) ∧ 0 < countableKernelPower R 1 (.inl x) (.inr z) := by
  have old := ENNReal.mul_pos (tsub_pos_iff_lt.mpr h1).ne' hp.ne'
  have new := ENNReal.mul_pos h0.ne' hp.ne'
  exact ⟨disjointKernelSplice_stochastic P Q hP hQ x y z ε h1.le,
    by simpa [disjointKernelSplice] using old, by simpa [disjointKernelSplice] using new,
    by simpa [countableKernelPower_one, disjointKernelSplice] using new⟩

end ProSto.Markov
