import ProSto.Martingales.UpcrossingVisitExtraction

/-!
# Visits obtained from liminf/limsup separation

Source: `ch-martingales.tex`, proof of `mondes`, lines 2114–2120. Once rational
`a < b` are chosen strictly between the liminf and limsup, the source asserts
infinitely many strict visits below `a` and above `b`, then invokes the finite
upcrossing extraction. This file proves exactly that visit/extraction step.
The selection of rational endpoints from nonconvergence, and the equivalence
between the recursive source sum `N∞` and arbitrarily long chains, remain
separate gaps.
-/

open Filter

namespace ProSto.Martingales

/-- A strict liminf bound yields infinitely many strict visits below the
chosen real threshold. -/
theorem infinite_strict_low_visits_of_liminf_lt
    (x : ℕ → ℝ) {a : ℝ}
    (h : Filter.liminf (fun n => (x n : EReal)) atTop < (a : EReal)) :
    {n : ℕ | x n < a}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  have hfreq : ∃ᶠ n in atTop, (x n : EReal) < (a : EReal) :=
    frequently_lt_of_liminf_lt (u := fun n => (x n : EReal)) (hu := by isBoundedDefault) h
  have hex : ∃ n, N < n ∧ (x n : EReal) < (a : EReal) := by
    by_contra hno
    have hev : ∀ᶠ n in atTop, ¬((x n : EReal) < (a : EReal)) := by
      apply Filter.eventually_atTop.mpr
      refine ⟨N + 1, ?_⟩
      intro n hn hlt
      exact hno ⟨n, by omega, hlt⟩
    exact hfreq hev
  obtain ⟨n, hn, hlt⟩ := hex
  exact ⟨n, by simpa using hlt, hn⟩

/-- A strict limsup bound yields infinitely many strict visits above the
chosen real threshold. -/
theorem infinite_strict_high_visits_of_lt_limsup
    (x : ℕ → ℝ) {b : ℝ}
    (h : (b : EReal) < Filter.limsup (fun n => (x n : EReal)) atTop) :
    {n : ℕ | b < x n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  have hfreq : ∃ᶠ n in atTop, (b : EReal) < (x n : EReal) :=
    frequently_lt_of_lt_limsup (u := fun n => (x n : EReal)) (hu := by isBoundedDefault) h
  have hex : ∃ n, N < n ∧ (b : EReal) < (x n : EReal) := by
    by_contra hno
    have hev : ∀ᶠ n in atTop, ¬((b : EReal) < (x n : EReal)) := by
      apply Filter.eventually_atTop.mpr
      refine ⟨N + 1, ?_⟩
      intro n hn hlt
      exact hno ⟨n, by omega, hlt⟩
    exact hfreq hev
  obtain ⟨n, hn, hlt⟩ := hex
  exact ⟨n, by simpa using hlt, hn⟩

/-- The liminf/limsup visit step in `mondes`, followed by the already
formalized ordered extraction of every finite number of crossings. -/
theorem arbitrarily_many_source_upcrossing_chains_of_liminf_lt_limsup
    (x : ℕ → ℝ) {a b : ℝ} (hab : a < b)
    (hLow : Filter.liminf (fun n => (x n : EReal)) atTop < (a : EReal))
    (hHigh : (b : EReal) < Filter.limsup (fun n => (x n : EReal)) atTop) :
    ∀ k start : ℕ, HasUpcrossingChain x a b k start := by
  exact arbitrarily_many_upcrossings_of_infinite_visits x a b hab
    (infinite_strict_low_visits_of_liminf_lt x hLow)
    (infinite_strict_high_visits_of_lt_limsup x hHigh)

end ProSto.Martingales
