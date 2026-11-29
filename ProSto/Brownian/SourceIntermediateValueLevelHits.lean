import ProSto.Brownian.SourceIntegerThresholdLimsup
import ProSto.Brownian.BrownianLevelHittingTime

/-! The inference from (iii) to (iv) in the Brownian path theorem,
French proof lines 694–695. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ProSto.Brownian

/-- Infinite upper and lower limits put values on either side of each real
level after every cutoff. Continuity supplies an exact intervening hit. -/
theorem continuous_path_hits_levels_of_extreme_limits
    {f : ℝ≥0 → ℝ} (hc : Continuous f)
    (hi : liminf (fun t => (f t : EReal)) atTop = ⊥)
    (hs : limsup (fun t => (f t : EReal)) atTop = ⊤) :
    ∀ (a : ℝ) (T : ℝ≥0), ∃ t, T < t ∧ f t = a := by
  have below (a : ℝ) (R : ℝ≥0) : ∃ t, R ≤ t ∧ f t < a := by
    have h : liminf (fun t => (f t : EReal)) atTop < (a : EReal) := by simp [hi]
    exact frequently_atTop.mp ((frequently_lt_of_liminf_lt) h |>.mono
      (fun _ ht => EReal.coe_lt_coe_iff.mp ht)) R
  have above (a : ℝ) (R : ℝ≥0) : ∃ t, R ≤ t ∧ a < f t := by
    have h : (a : EReal) < limsup (fun t => (f t : EReal)) atTop := by simp [hs]
    exact frequently_atTop.mp ((frequently_lt_of_lt_limsup) h |>.mono
      (fun _ ht => EReal.coe_lt_coe_iff.mp ht)) R
  intro a T
  obtain ⟨t, ht, he⟩ :=
    continuous_path_hits_each_level_after_every_time f hc below above a (T + 1)
  exact ⟨t, (lt_add_one T).trans_le ht, he⟩

/-- For the original scalar French Brownian motion, a single full-measure
event gives the unbounded hit-time set and the finite first hitting time for
every real level, by (iii), path continuity and the intermediate value theorem. -/
theorem IsFrenchSourceBrownian.level_hits_by_intermediate_value
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    let X := fun t ω => B t ω 0
    ∀ᵐ ω ∂P, ∀ a : ℝ, (∀ T : ℝ≥0, ∃ t, T < t ∧ X t ω = a) ∧
      ¬ BddAbove (levelHitTimes (fun t => X t ω) a) ∧ brownianLevelHittingTime X a ω < ∞ := by
  let X := fun t ω => B t ω 0
  have hX : IsBrownianReal X P :=
    hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  filter_upwards [hB.integer_threshold_limsup_liminf h0, hX.cont] with ω hω hc
  have hhit := continuous_path_hits_levels_of_extreme_limits hc
    (hω.2.2.2.symm.trans hω.2.1) (hω.2.2.1.symm.trans hω.1)
  intro a
  obtain ⟨t, _, ht⟩ := hhit a 0
  refine ⟨hhit a, not_bddAbove_iff.mpr ?_, lt_top_iff_ne_top.mpr
    ((brownianLevelHittingTime_ne_top_iff X a ω).mpr ⟨t, ht⟩)⟩
  intro T
  obtain ⟨t, hT, ht⟩ := hhit a T
  exact ⟨t, ht, hT⟩

end ProSto.Brownian
