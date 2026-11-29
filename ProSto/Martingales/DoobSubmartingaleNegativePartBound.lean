import ProSto.Martingales.SubmartingaleIntegralMonotonicity

/-!
# Bounding the negative part in Doob's `L¹` submartingale theorem

Source: `ch-martingales.tex`, proof of `doobsousmartborL1`, lines 1855–1860.
The printed argument writes `E[X_n] = E[X_n⁺] - E[X_n⁻]`, uses
`E[X_n] ≥ E[X_0]`, and bounds `E[X_n⁺]` by its supremum. -/

open MeasureTheory

namespace ProSto.Martingales

/-- The source estimate for the negative part of an integrable submartingale.
The boundedness hypothesis makes the real supremum of the positive-part
expectations a genuine upper bound. -/
theorem submartingale_negativePart_integral_le_sSup
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hPositiveBounded : BddAbove
      (Set.range fun k : ℕ => ∫ ω, max (X k ω) 0 ∂μ))
    (n : ℕ) :
    ∫ ω, max (-X n ω) 0 ∂μ ≤
      sSup (Set.range fun k : ℕ => ∫ ω, max (X k ω) 0 ∂μ) -
        ∫ ω, X 0 ω ∂μ := by
  have hPositiveIntegrable (k : ℕ) :
      Integrable (fun ω => max (X k ω) 0) μ :=
    (hX.integrable k).pos_part
  have hNegativeIntegrable (k : ℕ) :
      Integrable (fun ω => max (-X k ω) 0) μ :=
    (hX.integrable k).neg_part
  have hDecomposition :
      ∫ ω, X n ω ∂μ =
        ∫ ω, max (X n ω) 0 ∂μ - ∫ ω, max (-X n ω) 0 ∂μ := by
    rw [← integral_sub (hPositiveIntegrable n) (hNegativeIntegrable n)]
    apply integral_congr_ae
    filter_upwards with ω
    by_cases h : 0 ≤ X n ω
    · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    · have h' : X n ω < 0 := lt_of_not_ge h
      simp [max_eq_right (le_of_lt h'), max_eq_left (neg_nonneg.mpr (le_of_lt h'))]
  have hExpectationMonotone :
      ∫ ω, X 0 ω ∂μ ≤ ∫ ω, X n ω ∂μ :=
    submartingale_integral_mono ℱ X hX (Nat.zero_le n)
  have hPositiveLeSup :
      ∫ ω, max (X n ω) 0 ∂μ ≤
        sSup (Set.range fun k : ℕ => ∫ ω, max (X k ω) 0 ∂μ) :=
    le_csSup hPositiveBounded (Set.mem_range_self n)
  rw [hDecomposition] at hExpectationMonotone
  linarith

end ProSto.Martingales
