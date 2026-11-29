import Mathlib
import ProSto.Martingales.UpcrossingLiminfVisits

/-!
# Rational thresholds for the converse in `mondes`

Source: `ch-martingales.tex`, proof of `mondes`, lines 2114–2119. The course
chooses rational `a < b` strictly between the liminf and limsup of a
nonconvergent real sequence. This module derives that choice in `EReal` and
rational density. The subsequent infinite-crossing contradiction still needs
the identification of the recursive count `N∞` with the first-passage state.
-/

open Filter
open scoped Topology

namespace ProSto.Martingales

/-- For an `EReal`-valued sequence, equality of liminf and limsup implies
convergence to that common value, as used contrapositive in the source proof. -/
theorem nonconvergent_ereal_sequence_has_strict_liminf_limsup
    (x : ℕ → ℝ)
    (h : ¬ ∃ l : EReal, Tendsto (fun n => (x n : EReal)) atTop (𝓝 l)) :
    Filter.liminf (fun n => (x n : EReal)) atTop <
      Filter.limsup (fun n => (x n : EReal)) atTop := by
  by_contra hlt
  have hlim := liminf_le_limsup (u := fun n => (x n : EReal)) (f := atTop)
  have heq : Filter.liminf (fun n => (x n : EReal)) atTop =
      Filter.limsup (fun n => (x n : EReal)) atTop := by
    exact le_antisymm hlim (le_of_not_gt hlt)
  have htendsto : Tendsto (fun n => (x n : EReal)) atTop
      (𝓝 (Filter.limsup (fun n => (x n : EReal)) atTop)) :=
    tendsto_of_liminf_eq_limsup heq rfl
  exact h ⟨_, htendsto⟩

/-- The source's nonconvergence step: choose two rational thresholds strictly
between liminf and limsup. The returned inequalities use the canonical
`ℚ → ℝ → EReal` coercion. -/
theorem exists_rational_thresholds_between_liminf_limsup
    (x : ℕ → ℝ)
    (h : ¬ ∃ l : EReal, Tendsto (fun n => (x n : EReal)) atTop (𝓝 l)) :
    ∃ a b : ℚ,
      Filter.liminf (fun n => (x n : EReal)) atTop < ((a : ℝ) : EReal) ∧
      ((a : ℝ) : EReal) < ((b : ℝ) : EReal) ∧
      ((b : ℝ) : EReal) < Filter.limsup (fun n => (x n : EReal)) atTop := by
  have hstrict := nonconvergent_ereal_sequence_has_strict_liminf_limsup x h
  obtain ⟨a, hlow, habove⟩ := EReal.exists_rat_btwn_of_lt hstrict
  obtain ⟨b, hab, hhigh⟩ := EReal.exists_rat_btwn_of_lt habove
  exact ⟨a, b, hlow, hab, hhigh⟩

end ProSto.Martingales
