import ProSto.Conditioning.SourceConditionalL2LeastSquares
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Source occurrence `ch-conditionnement.tex:claim-775-136`, lines 775–825.
The discrete conditioning figure identifies conditional expectation as the
least-squares approximation among functions measurable with respect to the
observation. Its finite equiprobable example has bounded X, hence satisfies
the square-integrability needed for this precise least-squares statement. -/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- For a square-integrable variable, the conditional expectation given a
real observation is the least-squares approximation in the subspace of
`sigma(Y)`-measurable L² classes. -/
theorem sourceConditionalExpectation_givenY_best_approximation
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (Y : Ω → ℝ) (hY : Measurable Y)
    (X : Ω → ℝ) (hX : MemLp X 2 P) :
    let B := MeasurableSpace.comap Y (borel ℝ)
    letI : MeasurableSpace Ω := mΩ
    letI : Fact (B ≤ mΩ) := ⟨hY.comap_le⟩
    ∀ g : lpMeas ℝ ℝ B 2 P,
      ‖hX.toLp X - (condExpL2 ℝ ℝ hY.comap_le (hX.toLp X) : Lp ℝ 2 P)‖ ^ 2 ≤
        ‖hX.toLp X - (g : Lp ℝ 2 P)‖ ^ 2 := by
  let B := MeasurableSpace.comap Y (borel ℝ)
  letI : MeasurableSpace Ω := mΩ
  letI : Fact (B ≤ mΩ) := ⟨hY.comap_le⟩
  simpa [B] using
    sourceL2_condExpL2_least_squares P B hY.comap_le (hX.toLp X)

/-- In a finite-measure model, the L² projection used in the least-squares
statement is the ordinary integrable conditional expectation. -/
theorem sourceConditionalExpectation_givenY_L2_eq_condExp
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y)
    (X : Ω → ℝ) (hX : MemLp X 2 P) :
    (condExpL2 ℝ ℝ hY.comap_le (hX.toLp X) : Ω → ℝ) =ᵐ[P]
      P[X | MeasurableSpace.comap Y (borel ℝ)] := by
  exact hX.condExpL2_ae_eq_condExp hY.comap_le

end ProSto.Conditioning
