import Mathlib

/-! The actual inverse of a nondecreasing divergent clock, with flat steps
allowed. The index is immediately before the first epoch strictly above the
observation time, so its interval contains the time even when epochs repeat.
-/

open Filter
open scoped NNReal Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILClockIndex (τ : ℕ → ℝ≥0) (t : ℝ≥0) : ℕ := by
  classical
  exact if h : ∃ n, t < τ n then Nat.find h - 1 else 0

theorem iidRealLILClockIndex_bounds (τ : ℕ → ℝ≥0) (h0 : τ 0 = 0)
    (hτ : Tendsto τ atTop atTop) (t : ℝ≥0) :
    τ (iidRealLILClockIndex τ t) ≤ t ∧ t < τ (iidRealLILClockIndex τ t + 1) := by
  have hex : ∃ n, t < τ n := (hτ.eventually_gt_atTop t).exists
  have hn : Nat.find hex ≠ 0 := by
    intro he
    have hh := Nat.find_spec hex
    rw [he, h0] at hh
    exact (not_lt_of_ge (show (0 : ℝ≥0) ≤ t from bot_le)) hh
  have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero hn
  have hsucc : Nat.find hex - 1 + 1 = Nat.find hex := Nat.sub_add_cancel hpos
  rw [iidRealLILClockIndex, dite_eq_left hex, hsucc]
  exact ⟨le_of_not_gt (Nat.find_min hex (Nat.sub_lt hpos (by decide))), Nat.find_spec hex⟩

theorem iidRealLILClockIndex_tendsto (τ : ℕ → ℝ≥0) (h0 : τ 0 = 0)
    (hm : Monotone τ) (hτ : Tendsto τ atTop atTop) :
    Tendsto (iidRealLILClockIndex τ) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop (τ N)] with t ht
  have hb := iidRealLILClockIndex_bounds τ h0 hτ t
  by_contra hn
  have hi : iidRealLILClockIndex τ t + 1 ≤ N := by omega
  exact (lt_irrefl t) (((hb.2.trans_le (hm hi)).trans_le ht))

end ProSto.Basics
