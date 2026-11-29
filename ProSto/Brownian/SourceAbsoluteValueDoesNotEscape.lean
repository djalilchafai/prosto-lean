import ProSto.Brownian.BmpropFullSourceTheorem
import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! The footnote in `ch-brownien.tex`, lines 597–598, on the absolute value
of a Brownian path at large times. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace ProSto.Brownian

/-- On one full-measure event the signed path has infinite upper and lower
excursions, yet its absolute value returns to zero arbitrarily late. -/
theorem brownian_abs_does_not_tend_to_infinity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    ∀ᵐ ω ∂P,
      Filter.limsup (fun t : ℝ≥0 => (B t ω : EReal)) atTop = ⊤ ∧
      Filter.liminf (fun t : ℝ≥0 => (B t ω : EReal)) atTop = ⊥ ∧
      Filter.liminf (fun t : ℝ≥0 => |B t ω|) atTop = 0 ∧
      ¬ Tendsto (fun t : ℝ≥0 => |B t ω|) atTop atTop := by
  filter_upwards [bmprop_full_source_paths hB hm] with ω h
  have hzero : ∃ᶠ t in atTop, B t ω = 0 := by
    apply frequently_atTop'.mpr
    intro s
    obtain ⟨t, ht, hst⟩ := not_bddAbove_iff.mp (h.2.2.1 0) s
    exact ⟨t, hst, ht⟩
  have hnonneg : ∀ᶠ t in atTop, 0 ≤ |B t ω| := Eventually.of_forall fun _ => abs_nonneg _
  have hsmall := hzero.mono (fun t ht => show |B t ω| ≤ 0 by simp [ht])
  refine ⟨h.2.1.2.2.1, h.2.1.2.2.2, ?_, ?_⟩
  · apply le_antisymm
    · exact liminf_le_of_frequently_le hsmall ⟨0, hnonneg⟩
    · exact le_liminf_of_le (IsCoboundedUnder.of_frequently_le hsmall) hnonneg
  · intro hlarge
    obtain ⟨t, ht, hpos⟩ := (hzero.and_eventually (hlarge.eventually (eventually_ge_atTop (1 : ℝ)))).exists
    norm_num [ht] at hpos

/-- In the original French one-dimensional model, the event that the absolute
value tends to infinity has probability zero. -/
theorem IsFrenchSourceBrownian.measure_abs_escape_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    P {ω | Tendsto (fun t : ℝ≥0 => |B t ω 0|) atTop atTop} = 0 := by
  have hs := hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have hm (t : ℝ≥0) : Measurable (fun ω => B t ω 0) := (measurable_pi_apply 0).comp (hB.measurable t)
  exact measure_eq_zero_iff_ae_notMem.mpr
    ((brownian_abs_does_not_tend_to_infinity hs hm).mono fun _ h => h.2.2.2)

end ProSto.Brownian
