import ProSto.Martingales.UpcrossingVisitExtraction

/-!
# Source first-passage times for upcrossings

Source: `ch-martingales.tex`, deterministic upcrossing construction and
criterion `mondes`, lines 2080–2120. We encode the recursive first low visit
`S_k` and following high visit `T_k` by `Option ℕ`; `none` is the source's
`+∞`. The existing `UpcrossingVisitExtraction` module handles arbitrary
finite ordered chains of low/high visits. This module first supplies the
source's least-hit recursion and its exact finite-time specification; it does
not yet identify the infinite sum `N∞` with the chain predicate or prove the
convergence criterion.
-/

namespace ProSto.Martingales

open Classical

/-- The least index at or after `start` satisfying `p`, with `none` for the
source value `+∞` when no such index exists. -/
noncomputable def firstIndexAfter (p : ℕ → Prop) (start : ℕ) : Option ℕ :=
  if h : ∃ n, start ≤ n ∧ p n then some (Nat.find h) else none

/-- Finite first hits satisfy the target predicate and lie after the start. -/
theorem firstIndexAfter_spec {p : ℕ → Prop} {start n : ℕ}
    (h : firstIndexAfter p start = some n) : start ≤ n ∧ p n := by
  classical
  unfold firstIndexAfter at h
  split at h
  · have hn : Nat.find ‹∃ n, start ≤ n ∧ p n› = n := by
      simpa using h
    subst n
    exact Nat.find_spec ‹∃ n, start ≤ n ∧ p n›
  · simp at h

/-- A first hit is no later than any other hit after the same starting index. -/
theorem firstIndexAfter_min {p : ℕ → Prop} {start n m : ℕ}
    (h : firstIndexAfter p start = some n) (hm : start ≤ m) (hpm : p m) :
    n ≤ m := by
  classical
  have hn := firstIndexAfter_spec h
  unfold firstIndexAfter at h
  split at h
  · have hmin := Nat.find_min' ‹∃ n, start ≤ n ∧ p n› ⟨hm, hpm⟩
    have heq : Nat.find ‹∃ n, start ≤ n ∧ p n› = n := by simpa using h
    simpa [heq] using hmin
  · simp at h

/-- `S_k,T_k` in the course, in a pair state after `k` completed recursion
steps. The first component is `S_k` and the second is `T_k`; `T₀=0`, while
`S₀` is unused. -/
noncomputable def upcrossingFirstPassageState (x : ℕ → ℝ) (a b : ℝ) :
    ℕ → Option ℕ × Option ℕ
  | 0 => (none, some 0)
  | k + 1 =>
      let previous := upcrossingFirstPassageState x a b k
      let s := match previous.2 with
        | none => none
        | some start => firstIndexAfter (fun n => x n ≤ a) start
      let t := match s with
        | none => none
        | some m => firstIndexAfter (fun n => b ≤ x n) m
      (s, t)

/-- At each recursion stage, the first coordinate is exactly the first low
visit after the preceding completed high visit. -/
theorem upcrossingFirstPassageState_low_spec
    (x : ℕ → ℝ) (a b : ℝ) (k : ℕ) {s t : ℕ}
    (h : upcrossingFirstPassageState x a b (k + 1) = (some s, some t)) :
    (match (upcrossingFirstPassageState x a b k).2 with
     | none => none
     | some start => firstIndexAfter (fun n => x n ≤ a) start) = some s := by
  simpa [upcrossingFirstPassageState] using congrArg Prod.fst h

/-- At each recursion stage, a finite high visit is the first high visit after
`S_k`, matching the displayed definition of `T_k`. -/
theorem upcrossingFirstPassageState_high_spec
    (x : ℕ → ℝ) (a b : ℝ) (k : ℕ) {s t : ℕ}
    (h : upcrossingFirstPassageState x a b (k + 1) = (some s, some t)) :
    firstIndexAfter (fun n => b ≤ x n) s = some t := by
  have hs := upcrossingFirstPassageState_low_spec x a b k h
  have hSecond := congrArg Prod.snd h
  simp only [upcrossingFirstPassageState] at hSecond
  rw [hs] at hSecond
  exact hSecond

end ProSto.Martingales
