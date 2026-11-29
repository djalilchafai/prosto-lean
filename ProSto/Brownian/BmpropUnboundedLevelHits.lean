import Mathlib

/-!
# The pathwise intermediate-value step for Brownian level hits

Source: `ch-brownien.tex`, theorem `bmprop` (iv), statement lines 600–606 and
proof line 691. The source says this follows from (iii), almost-sure path
continuity, and the intermediate value theorem. This module formalizes exactly
the deterministic pathwise implication: after every time, a continuous path
has values on both sides of each level, so it hits that level at a later time.
The probabilistic derivation of these tail excursions from (iii) remains an
upstream interface, rather than being assumed to follow from an unrelated
argument here.
-/

open scoped NNReal Topology

namespace ProSto.Brownian

/-- Times at which a real-valued path on nonnegative time equals `a`. -/
def levelHitTimes (f : ℝ≥0 → ℝ) (a : ℝ) : Set ℝ≥0 :=
  {t | f t = a}

/-- The pathwise content of the intermediate-value step in `bmprop` (iv).
    The two tail-excursion assumptions are the direct consequence of the
    limsup/liminf conclusions in item (iii). -/
theorem continuous_path_hits_each_level_after_every_time
    (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (hbelow : ∀ (a : ℝ) (R : ℝ≥0), ∃ s, R ≤ s ∧ f s < a)
    (habove : ∀ (a : ℝ) (R : ℝ≥0), ∃ t, R ≤ t ∧ a < f t) :
    ∀ a R, ∃ u, R ≤ u ∧ f u = a := by
  intro a R
  obtain ⟨s, hsR, hsa⟩ := hbelow a R
  obtain ⟨t, htR, hat⟩ := habove a R
  have hlevel : a ∈ Set.uIcc (f s) (f t) := by
    change min (f s) (f t) ≤ a ∧ a ≤ max (f s) (f t)
    exact ⟨(min_le_left _ _).trans (le_of_lt hsa),
      (le_of_lt hat).trans (le_max_right _ _)⟩
  obtain ⟨u, hu⟩ := intermediate_value_uIcc (f := f) hf.continuousOn hlevel
  have hu_eq : f u = a := hu.2
  have hu_between : u ∈ Set.uIcc s t := hu.1
  have hRmin : R ≤ min s t := le_min hsR htR
  have hu_ge : min s t ≤ u ∧ u ≤ max s t := by
    simpa [Set.uIcc] using hu_between
  refine ⟨u, ?_, hu_eq⟩
  exact hRmin.trans hu_ge.1

/-- Consequently, the set of times at which any fixed level is hit is
    unbounded above, which is the principal conclusion of `bmprop` (iv). -/
theorem levelHitTimes_not_bddAbove
    (f : ℝ≥0 → ℝ) (hf : Continuous f)
    (hbelow : ∀ (a : ℝ) (R : ℝ≥0), ∃ s, R ≤ s ∧ f s < a)
    (habove : ∀ (a : ℝ) (R : ℝ≥0), ∃ t, R ≤ t ∧ a < f t)
    (a : ℝ) : ¬ BddAbove (levelHitTimes f a) := by
  intro hbound
  obtain ⟨R, hR⟩ := hbound
  obtain ⟨u, hRu, hua⟩ :=
    continuous_path_hits_each_level_after_every_time f hf hbelow habove a (R + 1)
  have hu_mem : u ∈ levelHitTimes f a := hua
  have hu_le : u ≤ R := hR hu_mem
  have hRle : R + 1 ≤ u := hRu
  have : R + 1 ≤ R := hRle.trans hu_le
  exact (not_le_of_gt (by simp : R < R + 1)) this

end ProSto.Brownian
