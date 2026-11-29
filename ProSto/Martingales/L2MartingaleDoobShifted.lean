import ProSto.Martingales.DoobMaximalInfiniteLp

/-!
# The `p = 2` Doob estimate for a shifted tail

Source: `ch-martingales.tex`, theorem `martborL2`, lines 1664–1670.
This module specializes the already formalized infinite-horizon Doob inequality
to the shifted absolute-value process. The caller must provide its
submartingale and moment facts; the construction from the original martingale
is kept as the next explicit bridge rather than hidden in this wrapper.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Martingales

/-- Extended squared moment of the finite running maximum. This is written out
so that the interface does not expose the private helper used inside the
general Doob development. -/
noncomputable def shiftedTailFiniteMaximumMoment
    {Ω : Type*} (Y : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ≥0∞ :=
  fun ω => ENNReal.ofReal (max 0 (doobFiniteMaximum Y k ω) ^ (2 : ℝ))

/-- Doob's `p = 2` maximal estimate for a shifted martingale tail after taking
absolute values. The numerical constant specializes to four as in the course. -/
theorem shiftedTail_doob_p2
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (Y : ℕ → Ω → ℝ)
    (hY : Submartingale Y ℱ μ)
    (hYnonneg : ∀ k, 0 ≤ᵐ[μ] Y k)
    (hMoment : ∀ k, Integrable (fun ω => Y k ω ^ (2 : ℝ)) μ) :
    ∫⁻ ω, ⨆ k, shiftedTailFiniteMaximumMoment Y k ω ∂μ ≤
      4 * ⨆ k, ENNReal.ofReal (∫ ω, Y k ω ^ (2 : ℝ) ∂μ) := by
  have h := doob_maximal_infinite_rpow_bound μ ℱ Y hY hYnonneg 2 (by norm_num) hMoment
  convert h using 1
  · rfl
  · norm_num

end ProSto.Martingales
