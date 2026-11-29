import ProSto.Brownian.BmpropPositiveMarginalHalf
import ProSto.Brownian.BmpropRationalSupEvent
import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! The positive endpoint and supremum comparison in French lines 662–663. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProSto.Brownian

/-- At each positive time a zero-start real Brownian motion is positive with
probability one half. On continuous paths its positive endpoint also makes
the ordinary path supremum over the closed time interval positive. -/
theorem brownian_positive_endpoint_and_supremum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (t : ℝ≥0) (ht : 0 < t) :
    P {ω | 0 < X t ω} = 1 / 2 ∧
      P {ω | 0 < X t ω} ≤ P (positivePathSupremumEvent (B := X) t) := by
  constructor
  · rw [brownian_positive_marginal_half hX t ht.ne']
    simp [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
  · apply measure_mono_ae
    filter_upwards [hX.cont] with ω hc
    intro hx
    exact (pathSupremum_pos_iff_exists_positive_time t ht ω hc).mpr
      ⟨t, ⟨ht.le, le_rfl⟩, hx⟩

/-- The printed bound for the French scalar Brownian process, for every
strictly positive integer denominator n in the time 1/n. -/
theorem IsFrenchSourceBrownian.reciprocal_time_positive_endpoint_and_supremum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (n : ℕ) (hn : 0 < n) :
    let t := (1 / (n : ℝ≥0))
    let X := fun t ω => B t ω 0
    P {ω | 0 < X t ω} = 1 / 2 ∧
      P {ω | 0 < X t ω} ≤ P (positivePathSupremumEvent (B := X) t) := by
  exact brownian_positive_endpoint_and_supremum
    (hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0)
    (1 / (n : ℝ≥0)) (by positivity)

end ProSto.Brownian
