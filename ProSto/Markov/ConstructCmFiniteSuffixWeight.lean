import ProSto.Markov.ConstructCmCountableStateRecurrence

/-!
# Finite suffix factorization of the `construct-cm` path weight

Source: `ch-markov.tex:1075–1097`, finite-cylinder chaining. This module
isolates the algebra needed to pass from a fixed finite history to a finite
future cylinder: glue the two histories at their common endpoint and split
the transition product into its prefix and suffix factors.

This is a path-weight identity only. It does not yet partition a random
first-hit event or extend the resulting suffix-cylinder law to all Borel
events; those steps are needed for `StrongMarkovAtFirstHit`.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Markov

/-- Glue a prefix and a finite suffix at their common endpoint. The prefix
contains states `0,…,n`; the suffix contains states `n,…,n+m`. -/
def constructCmGlueFiniteSuffix {E : Type*} (n m : ℕ)
    (a : Fin (n + 1) → E) (b : Fin (m + 1) → E)
    (_hEnd : a (Fin.last n) = b 0) : Fin (n + m + 1) → E :=
  fun i => if hi : i.val ≤ n then a ⟨i.val, by omega⟩
    else b ⟨i.val - n, by omega⟩

/-- The source finite-cylinder mass factors at a shared endpoint. The first
product contains the transitions in the prefix and the second the transitions
in the suffix. -/
theorem constructCmEFinitePathWeight_glue_suffix
    {E : Type*} (ν : E → ℝ≥0∞) (K : E → E → ℝ≥0∞)
    (n m : ℕ) (a : Fin (n + 1) → E) (b : Fin (m + 1) → E)
    (hEnd : a (Fin.last n) = b 0) :
    constructCmEFinitePathWeight ν K (n + m)
        (constructCmGlueFiniteSuffix n m a b hEnd) =
      constructCmEFinitePathWeight ν K n a *
        (∏ j : Fin m, K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)) := by
  classical
  unfold constructCmEFinitePathWeight constructCmGlueFiniteSuffix
  rw [Fin.prod_univ_add]
  have hPrefix (i : Fin n) :
      (if h : (Fin.castAdd m i).val ≤ n then
        a ⟨(Fin.castAdd m i).val, by omega⟩
       else b ⟨(Fin.castAdd m i).val - n, by omega⟩) = a ⟨i.val, by omega⟩ := by
    have hiVal : (Fin.castAdd m i).val = i.val := rfl
    simp [hiVal, Nat.lt_succ_of_lt i.isLt]
  have hPrefixNext (i : Fin n) :
      (if h : (Fin.castAdd m i).val + 1 ≤ n then
        a ⟨(Fin.castAdd m i).val + 1, by omega⟩
       else b ⟨(Fin.castAdd m i).val + 1 - n, by omega⟩) =
        a ⟨i.val + 1, by omega⟩ := by
    have hiVal : (Fin.castAdd m i).val = i.val := rfl
    simp [hiVal, Nat.succ_le_of_lt i.isLt]
  have hSuffixStart (j : Fin m) :
      (if h : (Fin.natAdd n j).val ≤ n then
        a ⟨(Fin.natAdd n j).val, by omega⟩
       else b ⟨(Fin.natAdd n j).val - n, by omega⟩) = b ⟨j.val, by omega⟩ := by
    have hjVal : (Fin.natAdd n j).val = n + j.val := by rfl
    by_cases hj : j.val = 0
    · have hjZero : j = (⟨0, by omega⟩ : Fin m) := Fin.ext hj
      rw [hjZero]
      change (if h : n ≤ n then a ⟨n, by omega⟩ else b ⟨n - n, by omega⟩) =
        b ⟨0, by omega⟩
      have hidx : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
      rw [hidx]
      simp only [dite_eq_left (le_rfl : n ≤ n)]
      exact hEnd
    · have hjPos : 0 < j.val := Nat.pos_of_ne_zero hj
      change (if h : n + j.val ≤ n then a ⟨n + j.val, by omega⟩
        else b ⟨n + j.val - n, by omega⟩) = b ⟨j.val, by omega⟩
      simp [Nat.not_le_of_gt (by omega : n < n + j.val)]
  have hSuffixNext (j : Fin m) :
      (if h : (Fin.natAdd n j).val + 1 ≤ n then
        a ⟨(Fin.natAdd n j).val + 1, by omega⟩
       else b ⟨(Fin.natAdd n j).val + 1 - n, by omega⟩) =
        b ⟨j.val + 1, by omega⟩ := by
    have hjVal : (Fin.natAdd n j).val = n + j.val := by rfl
    change (if h : n + j.val + 1 ≤ n then a ⟨n + j.val + 1, by omega⟩
      else b ⟨n + j.val + 1 - n, by omega⟩) = b ⟨j.val + 1, by omega⟩
    simp [Nat.not_le_of_gt (by omega : n < n + j.val + 1)]
    congr 1
    apply Fin.ext
    change n + j.val + 1 - n = j.val + 1
    omega
  have hpre :
      (∏ i : Fin n, K
        (if h : (Fin.castAdd m i).val ≤ n then
          a ⟨(Fin.castAdd m i).val, by omega⟩
         else b ⟨(Fin.castAdd m i).val - n, by omega⟩)
        (if h : (Fin.castAdd m i).val + 1 ≤ n then
          a ⟨(Fin.castAdd m i).val + 1, by omega⟩
         else b ⟨(Fin.castAdd m i).val + 1 - n, by omega⟩)) =
      ∏ i : Fin n, K (a ⟨i.val, by omega⟩) (a ⟨i.val + 1, by omega⟩) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [hPrefix i, hPrefixNext i]
  have hsuf :
      (∏ j : Fin m, K
        (if h : (Fin.natAdd n j).val ≤ n then
          a ⟨(Fin.natAdd n j).val, by omega⟩
         else b ⟨(Fin.natAdd n j).val - n, by omega⟩)
        (if h : (Fin.natAdd n j).val + 1 ≤ n then
          a ⟨(Fin.natAdd n j).val + 1, by omega⟩
         else b ⟨(Fin.natAdd n j).val + 1 - n, by omega⟩)) =
      ∏ j : Fin m, K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [hSuffixStart j, hSuffixNext j]
  rw [hpre, hsuf]
  simp only [Nat.zero_le, ↓reduceDIte]
  ac_rfl

end ProSto.Markov
