import ProSto.Brownian.BrownianLevelHittingTime
import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! The archived Brownian level-hit and return argument, French lines 691–709. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProSto.Brownian

/-- The intermediate value theorem gives a visit to each level on the
same continuous Brownian path. -/
private theorem brownian_visits_every_level
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (hm : ∀ t, Measurable (X t)) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, ∃ t, X t ω = a := by
  have htail := bmprop_tailExcursions_ae hX hm (bmprop_unit_sup_positive_natural hX hm)
    (bmprop_unit_sup_positive_natural hX.neg (fun t => (hm t).neg))
  filter_upwards [htail, hX.cont] with ω hω hc
  intro a
  obtain ⟨s, _, hs⟩ := (hω 0 (-a)).2
  obtain ⟨t, _, ht⟩ := (hω 0 a).1
  have hs' : X s ω < a := by simpa using hs
  have hab : a ∈ Set.uIcc (X s ω) (X t ω) := by
    exact ⟨(min_le_left ..).trans hs'.le, ht.le.trans (le_max_right ..)⟩
  obtain ⟨r, _, hr⟩ := intermediate_value_uIcc (f := fun u => X u ω) hc.continuousOn hab
  exact ⟨r, hr⟩

/-- Apply finite hitting simultaneously at all levels to the Brownian
increments after each integer time. On one event every real level is hit
strictly after every cutoff, even though the required increment level
depends on the position at the cutoff. -/
theorem brownian_hits_every_level_after_cutoffs
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (hm : ∀ t, Measurable (X t)) :
    ∀ᵐ ω ∂P, ∀ (a : ℝ) (T : ℝ≥0), ∃ s, T < s ∧ X s ω = a := by
  let Y := fun (n : ℕ) (t : ℝ≥0) ω => X (n + t) ω - X n ω
  have hafter (n : ℕ) : ∀ᵐ ω ∂P, ∀ a : ℝ, ∃ s, Y n s ω = a :=
    brownian_visits_every_level (hX.shift n) (fun t => (hm _).sub (hm _))
  filter_upwards [ae_all_iff.mpr hafter] with ω hw
  intro a T
  obtain ⟨n, hn⟩ := exists_nat_gt T
  obtain ⟨s, hs⟩ := hw n (a - X n ω)
  have he : X (n + s) ω - X n ω = a - X n ω := hs
  exact ⟨n + s, hn.trans_le (le_add_of_nonneg_right s.property), by linarith only [he]⟩

/-- On the original French Brownian space the path leaves every bounded
interval, visits each real level infinitely often, and has finite first
hitting times. The infimum over strictly positive zero times is finite
and the zero set is unbounded. -/
theorem IsFrenchSourceBrownian.archived_level_hit_recurrence
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    let X := fun t ω => B t ω 0
    ∀ᵐ ω ∂P, X 0 ω = 0 ∧
      (∀ R : ℝ, 0 < R → ∃ t, X t ω ∉ Set.Icc (-R) R) ∧
      (∀ a : ℝ, ¬ BddAbove (levelHitTimes (fun t => X t ω) a) ∧
        (levelHitTimes (fun t => X t ω) a).Infinite ∧ brownianLevelHittingTime X a ω < ∞) ∧
      (¬ BddAbove (levelHitTimes (fun t => X t ω) 0) ↔
        (⨅ t : ℝ≥0, ⨅ (_ : 0 < t ∧ X t ω = 0), (t : ℝ≥0∞)) < ∞) := by
  let X := fun t ω => B t ω 0
  have hX : IsBrownianReal X P := hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply 0).comp (hB.measurable t)
  filter_upwards [brownian_hits_every_level_after_cutoffs hX hm, h0] with ω hhit hz
  have hub (a : ℝ) : ¬ BddAbove (levelHitTimes (fun t => X t ω) a) := by
    apply not_bddAbove_iff.mpr
    intro T
    obtain ⟨s, hs, h⟩ := hhit a T
    exact ⟨s, h, hs⟩
  refine ⟨congrFun hz 0, ?_, ?_, ?_⟩
  · intro R _
    obtain ⟨s, _, hs⟩ := hhit (R + 1) 0
    exact ⟨s, fun h => (by linarith [h.2] : False)⟩
  · intro a
    obtain ⟨s, _, hs⟩ := hhit a 0
    exact ⟨hub a, fun h => hub a h.bddAbove,
      lt_top_iff_ne_top.mpr ((brownianLevelHittingTime_ne_top_iff X a ω).mpr ⟨s, hs⟩)⟩
  · constructor
    · intro hu
      obtain ⟨s, hs, ht⟩ := not_bddAbove_iff.mp hu 0
      exact (iInf₂_le s ⟨ht, hs⟩).trans_lt ENNReal.coe_lt_top
    · intro _
      exact hub 0

end ProSto.Brownian
