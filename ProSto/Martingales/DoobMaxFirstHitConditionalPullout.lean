import ProSto.Martingales.DoobMaxFirstHitMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Pulling the first-crossing indicator into a conditional expectation

Source: `ch-martingales.tex`, proof of `doobmaxineq` (i), lines 1541–1544.
For the first-crossing event `A = {T = k} ∈ ℱ_k`, the text uses
`E(X_n | ℱ_k) 1_A = E(X_n 1_A | ℱ_k)`. This module proves that identity from
the conditional-expectation pull-out property, using the event measurability
established in `DoobMaxFirstHitMeasurable`. It does not use the
submartingale inequality or take expectations.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The first-crossing indicator can be moved inside the conditional
expectation, as in the displayed calculation for `doobmaxineq` (i). -/
theorem condExp_mul_first_hit_indicator
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hXadapted : Adapted ℱ X) (r : ℝ) (k n : ℕ)
    (hXn : Integrable (X n) μ) :
    (μ[X n | ℱ k]) *
        Set.indicator (doobFirstHitAt X r k) (fun _ => (1 : ℝ)) =ᵐ[μ]
      μ[(fun ω => X n ω *
        Set.indicator (doobFirstHitAt X r k) (fun _ => (1 : ℝ)) ω) | ℱ k] := by
  let A : Set Ω := doobFirstHitAt X r k
  let I : Ω → ℝ := Set.indicator A (fun _ => (1 : ℝ))
  have hA : MeasurableSet[ℱ k] A := by
    exact doob_first_hit_event_measurable ℱ X hXadapted r k
  have hI : StronglyMeasurable[ℱ k] I := by
    exact stronglyMeasurable_const.indicator hA
  have hAmeas : MeasurableSet A := (ℱ.le k) A hA
  have hProduct : Integrable (fun ω => X n ω * I ω) μ := by
    have hIndicator : Integrable (Set.indicator A (X n)) μ := hXn.indicator hAmeas
    apply hIndicator.congr
    filter_upwards with ω
    by_cases hω : ω ∈ A <;> simp [I, hω]
  have hPull := condExp_mul_of_stronglyMeasurable_right hI hProduct hXn
  change (μ[X n | ℱ k]) * I =ᵐ[μ] μ[X n * I | ℱ k]
  exact hPull.symm

end ProSto.Martingales
