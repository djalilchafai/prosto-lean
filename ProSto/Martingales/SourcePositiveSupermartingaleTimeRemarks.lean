import Mathlib
import ProSto.Martingales.SourcePositiveSupermartingaleProofLimit

/-!
# Footnotes on discrete versus continuous time in the proof of `doobsurmartpos`

Source: `ch-martingales.tex`, footnotes at lines 1755–1759 and 1779–1784.

* Discrete time: stopping at the first `n` with `Aₙ > R` overshoots `R`
  (paths move by jumps), hence the shifted time `inf {n : A_{n+1} > R}`.
* Continuous time with continuous paths: at `t = inf {s ≥ 0 : a(s) > R}` one has
  `a(s ∧ t) ≤ R`; the index shift disappears.
* Continuous time: the threshold times need not tend to `+∞` (explosion in
  finite time), e.g. `a(s) = s/(1-s)` on `[0,1)`, where `t_R ≤ 1` for all `R`.
-/

open Filter Set

namespace ProSto.Martingales

/-- Lines 1755–1757: in discrete time, for `A` nondecreasing from `0`, the first
`n` with `Aₙ > R` may give `A` above `R` (here `A = (0,2,2,…)`, `R = 1`). -/
theorem source_discrete_unshifted_threshold_overshoots :
    ∃ A : ℕ → ℝ, A 0 = 0 ∧ Monotone A ∧ ∃ h : ∃ n, (1 : ℝ) < A n, (1 : ℝ) < A (Nat.find h) :=
  ⟨fun n => if n = 0 then 0 else 2, by simp, fun i j hij => by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj] <;> omega,
    ⟨1, by norm_num⟩, Nat.find_spec (p := fun n => (1 : ℝ) < if n = 0 then 0 else 2)
      ⟨1, by norm_num⟩⟩

/-- Lines 1757–1759: with continuous paths the shift disappears: if `a` is
continuous on `[0,∞)`, `a 0 ≤ R`, and `t = inf {s ≥ 0 : a s > R}` (this set
being nonempty), then `a (s ∧ t) ≤ R` for all `s ≥ 0`. -/
theorem source_continuous_threshold_no_shift (a : ℝ → ℝ) (ha : ContinuousOn a (Ici 0))
    (R : ℝ) (h0 : a 0 ≤ R) (hne : ∃ s, 0 ≤ s ∧ R < a s) :
    ∀ s, 0 ≤ s → a (min s (sInf {s | 0 ≤ s ∧ R < a s})) ≤ R := by
  set S := {s | 0 ≤ s ∧ R < a s}
  have hbdd : BddBelow S := ⟨0, fun s hs => hs.1⟩
  have hSne : S.Nonempty := hne
  set t := sInf S
  have ht0 : 0 ≤ t := le_csInf hSne fun s hs => hs.1
  have hbelow : ∀ u, 0 ≤ u → u < t → a u ≤ R := by
    intro u hu hut
    by_contra h
    exact absurd (csInf_le hbdd ⟨hu, lt_of_not_ge h⟩) (not_le.mpr hut)
  have hat : a t ≤ R := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h]; exact h0
    · have hc : ContinuousWithinAt a (Ico 0 t) t :=
        ((ha t (show t ∈ Ici (0:ℝ) from ht0)).mono Ico_subset_Ici_self)
      have : (nhdsWithin t (Ico 0 t)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h.ne]
        exact ⟨h.le, le_rfl⟩
      exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun u hu => hbelow u hu.1 hu.2)
  intro s hs
  rcases le_total s t with hst | hst
  · rw [min_eq_left hst]
    rcases hst.lt_or_eq with h | h
    · exact hbelow s hs h
    · rw [h]; exact hat
  · rw [min_eq_right hst]; exact hat

/-- Lines 1782–1784: in continuous time, threshold times need not tend to
`+∞`: for the path `a(s) = s/(1-s)`, finite on `[0,1)` and exploding at `1`,
`t_R = inf {s ∈ [0,1) : a s > R}` satisfies `t_R ≤ 1` for every `R`. -/
theorem source_continuous_explosion_threshold_bounded :
    let a : ℝ → ℝ := fun s => s / (1 - s)
    (∀ R : ℝ, {s | 0 ≤ s ∧ s < 1 ∧ R < a s}.Nonempty) ∧
    (∀ R : ℝ, sInf {s | 0 ≤ s ∧ s < 1 ∧ R < a s} ≤ 1) ∧
    ¬ Tendsto (fun R : ℝ => sInf {s | 0 ≤ s ∧ s < 1 ∧ R < a s}) atTop atTop := by
  intro a
  have hne : ∀ R : ℝ, {s | 0 ≤ s ∧ s < 1 ∧ R < a s}.Nonempty := by
    intro R
    set c := max R 0 + 1 with hc
    have hc1 : 1 ≤ c := by simp [hc]
    refine ⟨c / (c + 1), by positivity, by
      rw [div_lt_one (by linarith)]; linarith, ?_⟩
    have h1 : 1 - c / (c + 1) = 1 / (c + 1) := by field_simp; ring
    simp only [a, h1]
    rw [div_div_div_cancel_right₀ (by linarith : (c + 1) ≠ 0), div_one]
    have : R ≤ max R 0 := le_max_left _ _
    linarith
  have hle : ∀ R : ℝ, sInf {s | 0 ≤ s ∧ s < 1 ∧ R < a s} ≤ 1 := by
    intro R
    obtain ⟨s, hs⟩ := hne R
    exact (csInf_le (s := {s | 0 ≤ s ∧ s < 1 ∧ R < a s}) ⟨0, fun x hx => hx.1⟩ hs).trans hs.2.1.le
  refine ⟨hne, hle, fun h => ?_⟩
  obtain ⟨R, hR⟩ := (h.eventually (eventually_gt_atTop (1 : ℝ))).exists
  exact absurd (hle R) (not_le.mpr hR)

end ProSto.Martingales
