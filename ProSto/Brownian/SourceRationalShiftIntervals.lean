import ProSto.Brownian.BmpropFullSourceTheorem
import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! Rational shifts and the absence of monotone intervals, French Brownian
proof lines 710–714. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- Oscillations at all nonnegative rational times exclude either monotonicity
direction on any order-connected time set containing two distinct times. -/
theorem no_monotonicity_on_interval_of_rational_oscillations
    {f : ℝ≥0 → ℝ} (hc : Continuous f) (hosc : HasRationalRightOscillation f)
    {I : Set ℝ≥0} (hi : I.OrdConnected) (hne : I.Nontrivial) :
    ¬ MonotoneOn f I ∧ ¬ AntitoneOn f I := by
  obtain ⟨a, ha, b, hb, hab⟩ := hne.exists_lt
  obtain ⟨hm, hn⟩ := no_monotone_or_antitoneOn_nontrivial_interval f hc hosc a b hab
  exact ⟨fun h => hm (h.mono (hi.out ha hb)), fun h => hn (h.mono (hi.out ha hb))⟩

/-- On one event of probability one, the two strict extrema inequalities hold
for every rational starting time and positive interval length, and the original
French Brownian path is monotone in neither direction on any nontrivial interval. -/
theorem IsFrenchSourceBrownian.rational_shift_oscillations_and_no_monotone_interval
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    let X := fun t ω => B t ω 0
    ∀ᵐ ω ∂P,
      (∀ q : NonnegativeRationalTime, ∀ ε : ℝ≥0, 0 < ε →
        let t := Real.toNNReal (q.1 : ℝ)
        sInf ((fun s => X s ω) '' Set.Icc t (t + ε)) < X t ω ∧
        X t ω < sSup ((fun s => X s ω) '' Set.Icc t (t + ε))) ∧
      (∀ I : Set ℝ≥0, I.OrdConnected → I.Nontrivial →
        ¬ MonotoneOn (fun t => X t ω) I ∧ ¬ AntitoneOn (fun t => X t ω) I) := by
  let X := fun t ω => B t ω 0
  have hX : IsBrownianReal X P :=
    hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply 0).comp (hB.measurable t)
  have hq (q : NonnegativeRationalTime) :
      ∀ᵐ ω ∂P, ω ∈ rightOscillationEvent (B := X) (Real.toNNReal (q.1 : ℝ)) :=
    bmprop_right_oscillations_natural hX hm _
  filter_upwards [ae_all_iff.mpr hq, hX.cont] with ω hω hc
  refine ⟨hω, ?_⟩
  have hosc : HasRationalRightOscillation (fun t => X t ω) := by
    intro q hq0 ε hε
    let t : ℝ≥0 := ⟨q, hq0⟩
    have he : Real.toNNReal (q : ℝ) = t :=
      Subtype.ext (Real.coe_toNNReal _ hq0)
    change sInf ((fun s => X s ω) '' Set.Icc t (t + ε)) < X t ω ∧
      X t ω < sSup ((fun s => X s ω) '' Set.Icc t (t + ε))
    simpa [he] using hω ⟨q, Rat.cast_nonneg.mp hq0⟩ ε hε
  exact fun _ hi hne => no_monotonicity_on_interval_of_rational_oscillations hc hosc hi hne

end ProSto.Brownian
