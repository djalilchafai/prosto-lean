import ProSto.Conditioning.ConditionalExpectationOnEventSourceFormula

/-! The total-expectation identity stated at `ch-conditionnement.tex:claim-1241-182`
(lines 1241–1243), using the already defined source conditional mean on an event. -/

open MeasureTheory
open scoped ENNReal
namespace ProSto.Conditioning

theorem sourceConditionalMean_total_expectation_identity
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Integrable X P)
    (A : Set Ω) (hA : MeasurableSet A)
    (hA0 : 0 < P A) (hA1 : P A < 1) :
    (∫ ω, X ω ∂P) =
      sourceMeanOnEvent P X A * P.real A +
        sourceMeanOnEvent P X Aᶜ * P.real Aᶜ := by
  have hAc : MeasurableSet Aᶜ := hA.compl
  have hpA : P.real A ≠ 0 := ne_of_gt
    (ENNReal.toReal_pos (ne_of_gt hA0) (measure_ne_top P A))
  have hPAc : 0 < P Aᶜ := by
    have hsum : P A + P Aᶜ = 1 := by
      rw [measure_add_measure_compl (μ := P) hA, measure_univ]
    apply pos_iff_ne_zero.mpr
    intro hz
    have hmass : P A = 1 := by simpa [hz] using hsum
    exact (ne_of_lt hA1) hmass
  have hpAc : P.real Aᶜ ≠ 0 := ne_of_gt
    (ENNReal.toReal_pos (ne_of_gt hPAc) (measure_ne_top P Aᶜ))
  rw [← integral_add_compl hA hX]
  dsimp [sourceMeanOnEvent]
  rw [div_mul_cancel₀ _ hpA, div_mul_cancel₀ _ hpAc]

end ProSto.Conditioning
