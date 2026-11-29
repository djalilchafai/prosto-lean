import ProSto.Martingales.SubmartingaleIntegralMonotonicity

/-!
# Bounded `L¹` controls positive-part expectations

Source: `ch-martingales.tex`, proof of `doobsousmartborL1`, lines 1861–1862.
The source sets `C = sup_n E[|X_n|]` and uses `E[X_n⁺] ≤ C`. This module
formalizes the boundedness transfer from absolute expectations to
positive-part expectations; it does not prove convergence. -/

open MeasureTheory

namespace ProSto.Martingales

/-- A uniform upper bound on the absolute expectations gives a uniform upper
bound on the positive-part expectations. Each coordinate is assumed
integrable, as it is for a submartingale. -/
theorem positivePart_integrals_bddAbove_of_abs_integrals_bddAbove
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (X : ℕ → Ω → ℝ)
    (hIntegrable : ∀ k : ℕ, Integrable (X k) μ)
    (hAbsBounded : BddAbove
      (Set.range fun k : ℕ => ∫ ω, |X k ω| ∂μ)) :
    BddAbove (Set.range fun k : ℕ => ∫ ω, max (X k ω) 0 ∂μ) := by
  obtain ⟨C, hC⟩ := hAbsBounded
  refine ⟨C, ?_⟩
  rintro y ⟨k, rfl⟩
  calc
    ∫ ω, max (X k ω) 0 ∂μ ≤ ∫ ω, |X k ω| ∂μ := by
      apply integral_mono_ae (hIntegrable k).pos_part (hIntegrable k).abs
      filter_upwards with ω
      by_cases h : 0 ≤ X k ω
      · simp [abs_of_nonneg h, max_eq_left h]
      · have hlt : X k ω < 0 := lt_of_not_ge h
        rw [max_eq_right (le_of_lt hlt), abs_of_neg hlt]
        exact neg_nonneg.mpr (le_of_lt hlt)
    _ ≤ C := hC (Set.mem_range_self k)

/-- The positive-part expectation family of a submartingale is bounded above
whenever its absolute expectations are bounded above. -/
theorem submartingale_positivePart_integrals_bddAbove
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hAbsBounded : BddAbove
      (Set.range fun k : ℕ => ∫ ω, |X k ω| ∂μ)) :
    BddAbove (Set.range fun k : ℕ => ∫ ω, max (X k ω) 0 ∂μ) :=
  positivePart_integrals_bddAbove_of_abs_integrals_bddAbove X hX.integrable
    hAbsBounded

end ProSto.Martingales
