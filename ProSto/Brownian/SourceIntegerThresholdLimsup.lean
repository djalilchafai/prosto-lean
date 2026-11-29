import ProSto.Brownian.BmpropFullSourceTheorem
import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! The countable threshold intersection and the use of continuity on
bounded intervals in the French Brownian proof, lines 684–689. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace ProSto.Brownian

/-- A continuous path that crosses every positive and negative integer level
must cross every finite level after any prescribed time. Its bounded initial
segment can be excluded by choosing the integer above the maximum of |f| there. -/
theorem tail_excursions_of_integer_crossings {f : ℝ≥0 → ℝ} (hc : Continuous f)
    (h : ∀ n : ℕ, (∃ t, (n : ℝ) + 1 < f t) ∧ (∃ t, f t < -((n : ℝ) + 1))) :
    ∀ T : ℝ≥0, ∀ M : ℝ, (∃ t, T < t ∧ M < f t) ∧ (∃ t, T < t ∧ f t < -M) := by
  intro T M
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hc.abs : IsCompact ((fun s => |f s|) '' Set.Icc 0 T)).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt (max C M)
  have hnC := (le_max_left C M).trans_lt hn
  have hnM := (le_max_right C M).trans_lt hn
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := h n
  have hb {s : ℝ≥0} (hs : s ≤ T) : |f s| ≤ C := hC ⟨s, ⟨s.property, hs⟩, rfl⟩
  constructor
  · refine ⟨p, ?_, by linarith⟩
    by_contra! he
    have := (le_abs_self (f p)).trans (hb he)
    linarith
  · refine ⟨q, ?_, by linarith⟩
    by_contra! he
    have := (neg_le_abs (f q)).trans (hb he)
    linarith

/-- On a single full-measure event of the original French Brownian space, the
global extrema are infinite and equal to the corresponding limits at infinity. -/
theorem IsFrenchSourceBrownian.integer_threshold_limsup_liminf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    let X := fun t ω => B t ω 0
    ∀ᵐ ω ∂P,
      bmpropGlobalSupremum (B := X) ω = ⊤ ∧ bmpropGlobalInfimum (B := X) ω = ⊥ ∧
      bmpropGlobalSupremum (B := X) ω = limsup (fun t => (X t ω : EReal)) atTop ∧
      bmpropGlobalInfimum (B := X) ω = liminf (fun t => (X t ω : EReal)) atTop := by
  let X := fun t ω => B t ω 0
  have hX : IsBrownianReal X P := hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply 0).comp (hB.measurable t)
  have hall := bmprop_allIntegerLevels_ae hX hm (bmprop_unit_sup_positive_natural hX hm)
    (bmprop_unit_sup_positive_natural hX.neg (fun t => (hm t).neg))
  filter_upwards [hall, hX.cont] with ω hω hc
  have hcros (n : ℕ) : (∃ t, (n : ℝ) + 1 < X t ω) ∧ (∃ t, X t ω < -((n : ℝ) + 1)) := by
    obtain ⟨p, _, hp⟩ := (mem_bmpropFiniteHorizonSupEvent_iff _ ω).mp (hω.1 n)
    obtain ⟨q, _, hq⟩ := (mem_bmpropFiniteHorizonSupEvent_iff _ ω).mp (hω.2 n)
    refine ⟨⟨_, by simpa using hp⟩, ⟨Real.toNNReal q, ?_⟩⟩
    exact lt_neg_of_lt_neg (by simpa using hq)
  have htail (T : ℝ≥0) (M : ℝ) :
      (∃ t, T ≤ t ∧ M < X t ω) ∧ (∃ t, T ≤ t ∧ X t ω < -M) := by
    obtain ⟨⟨p, hp, hv⟩, ⟨q, hq, hw⟩⟩ := tail_excursions_of_integer_crossings hc hcros T M
    exact ⟨⟨p, hp.le, hv⟩, ⟨q, hq.le, hw⟩⟩
  obtain ⟨hs, hi⟩ := bmprop_globalSupInf_eq_limsup_liminf_of_tailExcursions ω htail
  refine ⟨hs.trans (bmprop_limsup_eq_top_of_tailExcursions ω (fun T M => (htail T M).1)),
    hi.trans (bmprop_liminf_eq_bot_of_tailExcursions ω ?_), hs, hi⟩
  intro T M
  simpa using (htail T (-M)).2

end ProSto.Brownian
