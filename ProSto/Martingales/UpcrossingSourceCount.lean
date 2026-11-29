import ProSto.Martingales.UpcrossingFirstPassage

/-!
# The source count of completed upcrossings

Source: `ch-martingales.tex`, definition of `N∞`, lines 2087–2097. We represent
`T_k<∞` by a finite second component of the recursive first-passage state and
formalize the displayed infinite sum of indicators. Mathlib identifies that
sum with the extended cardinality of the set of completed crossing indices,
so finiteness of the source count is exactly finiteness of that support.
The comparison of this support with arbitrary ordered visit chains and the
full convergence criterion remain open.
-/

open scoped ENNReal

namespace ProSto.Martingales

open Classical

/-- Indices of completed source crossings `T_{k+1}<∞` (the source starts its
sum at `k=1`, while this Lean index starts at zero). -/
def upcrossingCompletionIndices (x : ℕ → ℝ) (a b : ℝ) : Set ℕ :=
  {k | ∃ t, (upcrossingFirstPassageState x a b (k + 1)).2 = some t}

/-- The source's `N∞`, as the ENNReal sum of the indicators of finite `T_k`.
The shift by one makes Lean's natural index start at zero. -/
noncomputable def sourceUpcrossingCount (x : ℕ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, (if k ∈ upcrossingCompletionIndices x a b then 1 else 0)

/-- The displayed indicator sum is the extended cardinality of its support,
using `∑' 1 = encard` on the subtype of completed crossing indices. -/
theorem sourceUpcrossingCount_eq_encard
    (x : ℕ → ℝ) (a b : ℝ) :
    sourceUpcrossingCount x a b = (upcrossingCompletionIndices x a b).encard := by
  classical
  let S := upcrossingCompletionIndices x a b
  change (∑' k : ℕ, if k ∈ S then (1 : ℝ≥0∞) else 0) = S.encard
  calc
    ∑' k : ℕ, (if k ∈ S then (1 : ℝ≥0∞) else 0) =
        ∑' k : S, (1 : ℝ≥0∞) := by
      symm
      calc
        ∑' k : S, (1 : ℝ≥0∞) =
            ∑' k : ℕ, S.indicator (fun _ => (1 : ℝ≥0∞)) k :=
          tsum_subtype S (fun _ => (1 : ℝ≥0∞))
        _ = ∑' k : ℕ, (if k ∈ S then (1 : ℝ≥0∞) else 0) := by
          simp [Set.indicator]
    _ = S.encard := ENNReal.tsum_set_one S

/-- The source count is finite exactly when only finitely many recursive
high-passage indices are completed. -/
theorem sourceUpcrossingCount_lt_top_iff_finite
    (x : ℕ → ℝ) (a b : ℝ) :
    sourceUpcrossingCount x a b < ⊤ ↔ (upcrossingCompletionIndices x a b).Finite := by
  rw [sourceUpcrossingCount_eq_encard, lt_top_iff_ne_top]
  simp

end ProSto.Martingales
