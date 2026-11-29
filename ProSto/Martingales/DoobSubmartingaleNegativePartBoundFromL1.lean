import ProSto.Martingales.DoobPositivePartExpectationsBounded
import ProSto.Martingales.DoobSubmartingaleNegativePartBound

/-!
# The negative-part estimate from the source `L¹` bound

Source: `ch-martingales.tex`, proof of `doobsousmartborL1`, lines 1855–1862.
The proof first derives a uniform bound on `E[X_k⁺]` from
`C = sup_k E[|X_k|]`, then combines it with
`E[X_n] = E[X_n⁺] - E[X_n⁻]` and `E[X_n] ≥ E[X_0]`. -/

open MeasureTheory

namespace ProSto.Martingales

/-- The source negative-part estimate under the bounded-`L¹` hypothesis. The
positive-expectation supremum is derived from the absolute-expectation bound,
not assumed separately. -/
theorem submartingale_negativePart_integral_le_sSup_of_abs_integrals_bddAbove
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hAbsBounded : BddAbove
      (Set.range fun k : ℕ => ∫ ω, |X k ω| ∂μ))
    (n : ℕ) :
    ∫ ω, max (-X n ω) 0 ∂μ ≤
      sSup (Set.range fun k : ℕ => ∫ ω, max (X k ω) 0 ∂μ) -
        ∫ ω, X 0 ω ∂μ := by
  apply submartingale_negativePart_integral_le_sSup ℱ X hX
    (submartingale_positivePart_integrals_bddAbove ℱ X hX hAbsBounded) n

end ProSto.Martingales
