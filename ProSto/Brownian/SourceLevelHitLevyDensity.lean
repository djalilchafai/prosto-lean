import ProSto.Brownian.BmhitFullSourceTheorem
import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! The density of the actual positive-level Brownian first hit, French lines 723–725. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProSto.Brownian

/-- The actual extended first hitting time on the original French Brownian
space has the pushforward of the displayed Lévy density and no mass at infinity.
Its real representative has this density with respect to Lebesgue measure. -/
theorem IsFrenchSourceBrownian.first_hit_levy_density
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (F : Filtration ℝ≥0 mΩ)
    (hF : BrownianCompleteFiltration P F) (a : ℝ) (ha : 0 < a) :
    let T := fun ω => ⨅ t : ℝ≥0, ⨅ (_ : B t ω 0 = a), (t : ℝ≥0∞)
    let f := fun t : ℝ => if 0 < t then
      ENNReal.ofReal (a / Real.sqrt (2 * Real.pi * t ^ 3) * Real.exp (-(a ^ 2) / (2 * t)))
      else 0
    P.map T = (volume.withDensity f).map ENNReal.ofReal ∧
      P.map (fun ω => (T ω).toReal) = volume.withDensity f ∧
      P {ω | T ω = ∞} = 0 ∧ (∫⁻ t, f t) = 1 := by
  let X := fun t ω => B t ω 0
  let T := brownianLevelHittingTime X a
  have hX : IsBrownianReal X P :=
    hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply 0).comp (hB.measurable t)
  obtain ⟨_, htr, hhit, _, hlaw⟩ := bmhit_full_source_theorem P F hF X hX hm a ha
  have hT (ω : Ω) : (⨅ t : ℝ≥0, ⨅ (_ : B t ω 0 = a), (t : ℝ≥0∞)) = T ω :=
    (brownianLevelHittingTime_eq_iInf X a ω).symm
  have hf (t : ℝ) : (if 0 < t then
      ENNReal.ofReal (a / Real.sqrt (2 * Real.pi * t ^ 3) * Real.exp (-(a ^ 2) / (2 * t)))
      else 0) = brownianLevyDensity a t := by
    by_cases ht : 0 < t <;> simp [brownianLevyDensity, brownianLevyDensityReal, ht, abs_of_pos ha]
  dsimp only
  simp only [hT, hf]
  have he : T =ᵐ[P] ENNReal.ofReal ∘ brownianLevelHittingReal X a := by
    filter_upwards [hhit] with ω hω
    exact (ENNReal.ofReal_toReal hω.1.ne).symm
  have hz : P {ω | T ω = ∞} = 0 := by
    have hfin : ∀ᵐ ω ∂P, T ω ≠ ∞ := hhit.mono fun _ hω => hω.1.ne
    simpa only [not_not] using ae_iff.mp hfin
  exact ⟨(Measure.map_congr he).trans
    ((Measure.map_map ENNReal.measurable_ofReal htr).symm.trans (congrArg (Measure.map ENNReal.ofReal) hlaw)),
    hlaw, hz, brownianLevyDensity_lintegral ha.ne'⟩

end ProSto.Brownian
