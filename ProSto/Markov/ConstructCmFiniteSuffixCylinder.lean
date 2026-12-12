import ProSto.Markov.ConstructCmFiniteSuffixWeight
import ProSto.Poisson.NonExplosionMarkovPathLaw

/-!
# Joint prefix and finite-suffix cylinders for the canonical path law

Source: `ch-markov.tex:1075–1097`. Combines the canonical finite-cylinder
law with the finite-weight splitting at a shared endpoint. It identifies the
event specifying a prefix and the following finite suffix with one full
prefix cylinder, and computes that event's probability.

This is still only the deterministic-time finite-cylinder bridge. Summing
over the histories on a random first-hit fiber and extending from suffix
cylinders to arbitrary Borel suffix events remain separate steps.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

/-- The finite segment of a full path beginning at time `n`. -/
def constructCmPathSuffixSegment {E : Type*} (n m : ℕ)
    (ω : ℕ → E) : Fin (m + 1) → E := fun j => ω (n + j.val)

/-- For the canonical embedded-chain law, a prefix followed by a finite
suffix cylinder has probability equal to the prefix weight times the
transition weight of the suffix, when the two blocks agree at their shared
state. -/
theorem constructCmPathLaw_prefix_suffix_cylinder
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (default : E) (n m : ℕ)
    (a : Fin (n + 1) → E) (b : Fin (m + 1) → E)
    (hEnd : a (Fin.last n) = b 0) :
    (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
      {ω | ProSto.Poisson.nonExplosionPathPrefixE n ω = a ∧
        constructCmPathSuffixSegment n m ω = b} =
      constructCmEFinitePathWeight ν K n a *
        (∏ j : Fin m, K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)) := by
  classical
  let c := constructCmGlueFiniteSuffix n m a b hEnd
  have hPrefixBlock (i : Fin (n + 1)) :
      c ⟨i.val, by omega⟩ = a i := by
    have hi : i.val ≤ n := by omega
    simp [c, constructCmGlueFiniteSuffix, hi]
  have hSuffixBlock (j : Fin (m + 1)) :
      c ⟨n + j.val, by omega⟩ = b j := by
    by_cases hj : j.val = 0
    · have hjZero : j = (⟨0, by omega⟩ : Fin (m + 1)) := Fin.ext hj
      rw [hjZero]
      change (if h : n ≤ n then a ⟨n, by omega⟩ else b ⟨n - n, by omega⟩) = b 0
      have hidx : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
      rw [hidx]
      simp only [dite_eq_left (le_rfl : n ≤ n)]
      exact hEnd
    · have hjPos : 0 < j.val := Nat.pos_of_ne_zero hj
      simp [c, constructCmGlueFiniteSuffix,
        Nat.not_le_of_gt (by omega : n < n + j.val)]
  have hBlocks :
      {ω | ProSto.Poisson.nonExplosionPathPrefixE (n + m) ω = c} =
        {ω | ProSto.Poisson.nonExplosionPathPrefixE n ω = a ∧
          constructCmPathSuffixSegment n m ω = b} := by
    ext ω
    constructor
    · intro h
      constructor
      · funext i
        have hi := congrFun h (⟨i.val, by omega⟩ : Fin (n + m + 1))
        simpa [ProSto.Poisson.nonExplosionPathPrefixE, c, hPrefixBlock] using hi
      · funext j
        have hj := congrFun h (⟨n + j.val, by omega⟩ : Fin (n + m + 1))
        simpa [ProSto.Poisson.nonExplosionPathPrefixE,
          constructCmPathSuffixSegment, c, hSuffixBlock] using hj
    · rintro ⟨ha, hb⟩
      funext k
      change ω k.val = c k
      by_cases hk : k.val ≤ n
      · let i : Fin (n + 1) := ⟨k.val, by omega⟩
        have hki : (⟨i.val, by omega⟩ : Fin (n + m + 1)) = k := by
          apply Fin.ext
          rfl
        have hω := congrFun ha i
        change ω i.val = a i at hω
        rw [← hki, hPrefixBlock]
        simpa [c, constructCmGlueFiniteSuffix, hk] using hω
      · let j : Fin (m + 1) := ⟨k.val - n, by omega⟩
        have hkj : (⟨n + j.val, by omega⟩ : Fin (n + m + 1)) = k := by
          apply Fin.ext
          simp [j]
          omega
        have hω := congrFun hb j
        change ω (n + j.val) = b j at hω
        rw [← hkj, hSuffixBlock]
        simpa [c, constructCmGlueFiniteSuffix, hk] using hω
  rw [← hBlocks]
  have hPreimage : {ω : ℕ → E |
      ProSto.Poisson.nonExplosionPathPrefixE (n + m) ω = c} =
      (ProSto.Poisson.nonExplosionPathPrefixE (n + m)) ⁻¹' {c} := by
    rfl
  rw [hPreimage, ← Measure.map_apply
    (ProSto.Poisson.measurable_nonExplosionPathPrefixE (E := E) (n + m))
    (measurableSet_singleton c)]
  rw [ProSto.Poisson.nonExplosionConstructCmPathLaw_prefix_cylinder
    ν hν K hK default (n + m) c]
  exact constructCmEFinitePathWeight_glue_suffix ν K n m a b hEnd

end ProSto.Markov
