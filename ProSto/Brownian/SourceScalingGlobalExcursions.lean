import ProSto.Brownian.BmpropFullSourceTheorem
import ProSto.Brownian.SourceScalarSpaceTimeScaling
import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! Brownian scaling and global level excursions in the French proof, lines 667–683. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- Both probability equalities in the scaling display, including the
supremum of the actual rescaled path on the intermediate interval. -/
theorem brownian_supremum_scaling_equalities
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hm : ∀ t, Measurable (X t)) (ε : ℝ≥0) (hε : 0 < ε) :
    let T := (ε ^ 2)⁻¹
    let Y := fun s ω => (ε : ℝ)⁻¹ * X (ε ^ 2 * s) ω
    P {ω | (ε : ℝ) < pathSupremum (B := X) 1 ω} =
      P {ω | 1 < pathSupremum (B := Y) T ω} ∧
    P {ω | 1 < pathSupremum (B := Y) T ω} =
      P {ω | 1 < pathSupremum (B := X) T ω} := by
  let T := (ε ^ 2)⁻¹
  let Y := fun s ω => (ε : ℝ)⁻¹ * X (ε ^ 2 * s) ω
  have hT : 0 < T := inv_pos.mpr (pow_pos hε 2)
  have hY : IsBrownianReal Y P := brownian_square_time_rescaling hX ε hε
  have hYm (t) : Measurable (Y t) := measurable_const.mul (hm _)
  have hpath := brownian_pathMap_law_eq hY hX hYm hm
  have heq : P {ω | 1 < pathSupremum (B := Y) T ω} =
      P {ω | 1 < pathSupremum (B := X) T ω} := by
    rw [measure_congr (ae_pathSupremum_gt_rational hY T hT 1),
      measure_congr (ae_pathSupremum_gt_rational hX T hT 1),
      bmpropRationalSupLevelEvent_eq_pathMap_preimage,
      bmpropRationalSupLevelEvent_eq_pathMap_preimage]
    have hmeas := bmpropPathSupLevelSet_measurable T 1
    rw [← Measure.map_apply (measurable_pi_iff.mpr hYm) hmeas, hpath,
      Measure.map_apply (measurable_pi_iff.mpr hm) hmeas]
  exact ⟨(bmprop_compactSup_scaling_probability hX hm ε hε).trans heq.symm, heq⟩

/-- As the real positive threshold tends to zero, the unit-interval
probabilities and the corresponding expanding-horizon probabilities tend to one. -/
theorem brownian_supremum_scaling_limits
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) (hm : ∀ t, Measurable (X t)) :
    let U := fun ε : ℝ≥0 => P {ω | (ε : ℝ) < pathSupremum (B := X) 1 ω}
    let V := fun ε : ℝ≥0 => P {ω | 1 < pathSupremum (B := X) (ε ^ 2)⁻¹ ω}
    Antitone U ∧ AntitoneOn V (Set.Ioi 0) ∧
      Tendsto U (𝓝[>] 0) (𝓝 1) ∧ Tendsto V (𝓝[>] 0) (𝓝 1) := by
  let U := fun ε : ℝ≥0 => P {ω | (ε : ℝ) < pathSupremum (B := X) 1 ω}
  let V := fun ε : ℝ≥0 => P {ω | 1 < pathSupremum (B := X) (ε ^ 2)⁻¹ ω}
  have hmU : Antitone U := fun _ _ hab => measure_mono (fun _ hy => lt_of_le_of_lt (NNReal.coe_le_coe.mpr hab) hy)
  have heq (ε : ℝ≥0) (hε : 0 < ε) : U ε = V ε :=
    bmprop_compactSup_scaling_probability hX hm ε hε
  have hseq := bmprop_unitSup_levelProbabilities_tendsto_one hX hm (bmprop_unit_sup_positive_natural hX hm)
  have hU : Tendsto U (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨n, hn⟩ := (hseq.eventually (lt_mem_nhds ha)).exists
      have hraw : a < U (bmpropTime n) := by
        change a < P {ω | (bmpropTime n : ℝ) < pathSupremum (B := X) 1 ω}
        rwa [measure_congr (ae_pathSupremum_gt_rational hX 1 (by norm_num) _)]
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (bmpropTime_pos n))] with ε hε
      exact hraw.trans_le (hmU hε.le)
    · intro b hb
      exact Eventually.of_forall fun ε => lt_of_le_of_lt (prob_le_one) hb
  have hmV : AntitoneOn V (Set.Ioi 0) := by
    intro a ha b hb hab
    rw [← heq a ha, ← heq b hb]
    exact hmU hab
  exact ⟨hmU, hmV, hU, hU.congr' (eventually_mem_nhdsWithin.mono fun ε hε => heq ε hε)⟩

/-- For any positive real level the French Brownian path has supremum
above that level and infimum below its negative, each with probability one. -/
theorem IsFrenchSourceBrownian.scaling_global_excursions
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (R : ℝ≥0) (hR : 0 < R) :
    let X := fun t ω => B t ω 0
    P {ω | ((R : ℝ) : EReal) < bmpropGlobalSupremum (B := X) ω} = 1 ∧
      P {ω | bmpropGlobalInfimum (B := X) ω < ((-(R : ℝ)) : EReal)} = 1 := by
  let X := fun t ω => B t ω 0
  have hX : IsBrownianReal X P :=
    hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply 0).comp (hB.measurable t)
  have hp := bmprop_finiteHorizonSup_probability_one_at_level hX hm
    (bmprop_unit_sup_positive_natural hX hm) R hR
  have hn := bmprop_finiteHorizonSup_probability_one_at_level hX.neg (fun t => (hm t).neg)
    (bmprop_unit_sup_positive_natural hX.neg (fun t => (hm t).neg)) R hR
  constructor
  · convert hp using 1
    apply measure_congr
    filter_upwards [hX.cont] with ω hc
    apply propext
    rw [bmpropFiniteHorizonSupEvent_iff_exists_time _ ω hc]
    simp [bmpropGlobalSupremum, lt_sSup_iff, X]
  · convert hn using 1
    apply measure_congr
    filter_upwards [hX.neg.cont] with ω hc
    apply propext
    rw [bmpropFiniteHorizonSupEvent_iff_exists_time _ ω hc]
    simp [bmpropGlobalInfimum, sInf_lt_iff, X, lt_neg]
    constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t, ?_⟩
    · rw [← EReal.coe_neg, EReal.coe_lt_coe_iff] at ht
      exact ht
    · rw [← EReal.coe_neg, EReal.coe_lt_coe_iff]
      exact ht

end ProSto.Brownian
