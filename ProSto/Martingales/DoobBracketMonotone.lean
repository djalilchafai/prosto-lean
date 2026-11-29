import ProSto.Martingales.DoobDecompositionBracket

/-!
# Nonnegativity and monotonicity of the finite oblique bracket

Source: `ch-martingales.tex`, theorem `doobdecomp` (ii)–(iii), lines
1359–1379 and proof lines 1460–1481. Each bracket increment is the conditional
expectation of a square, hence nonnegative almost surely. Finite addition then
gives the source's nonnegative increasing process. The limit at infinity and
its expectation are treated separately.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- Every one-step oblique bracket increment is nonnegative almost surely. -/
theorem obliqueBracketIncrement_nonneg_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (k : ℕ) :
    0 ≤ᵐ[μ] obliqueBracketIncrement ℱ μ M k := by
  exact condExp_nonneg (ae_of_all μ fun ω => sq_nonneg (M (k + 1) ω - M k ω))

/-- The finite bracket increases by its next nonnegative conditional-square
increment. -/
theorem obliqueBracket_le_succ_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (n : ℕ) :
    obliqueBracket ℱ μ M n ≤ᵐ[μ] obliqueBracket ℱ μ M (n + 1) := by
  filter_upwards [obliqueBracketIncrement_nonneg_ae ℱ M n] with ω hω
  change 0 ≤ obliqueBracketIncrement ℱ μ M n ω at hω
  have hsum : obliqueBracket ℱ μ M (n + 1) ω =
      obliqueBracket ℱ μ M n ω + obliqueBracketIncrement ℱ μ M n ω := by
    simp [obliqueBracket, Finset.sum_range_succ]
  rw [hsum]
  linarith

/-- The finite oblique bracket is nonnegative almost surely. -/
theorem obliqueBracket_nonneg_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (n : ℕ) :
    0 ≤ᵐ[μ] obliqueBracket ℱ μ M n := by
  induction n with
  | zero =>
      exact ae_of_all μ fun _ => le_rfl
  | succ n ih =>
      filter_upwards [ih, obliqueBracketIncrement_nonneg_ae ℱ M n] with ω hprev hstep
      change 0 ≤ obliqueBracket ℱ μ M n ω at hprev
      change 0 ≤ obliqueBracketIncrement ℱ μ M n ω at hstep
      have hsum : obliqueBracket ℱ μ M (n + 1) ω =
          obliqueBracket ℱ μ M n ω + obliqueBracketIncrement ℱ μ M n ω := by
        simp [obliqueBracket, Finset.sum_range_succ]
      change 0 ≤ obliqueBracket ℱ μ M (n + 1) ω
      rw [hsum]
      linarith

/-- On one event of probability one, the whole finite-bracket sequence is
nonnegative and increasing, as stated in the course. -/
theorem obliqueBracket_increasing_and_nonneg_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) :
    ∀ᵐ ω ∂μ,
      Monotone (fun n => obliqueBracket ℱ μ M n ω) ∧
      ∀ n, 0 ≤ obliqueBracket ℱ μ M n ω := by
  have hAdjacent : ∀ᵐ ω ∂μ, ∀ n,
      obliqueBracket ℱ μ M n ω ≤ obliqueBracket ℱ μ M (n + 1) ω :=
    ae_all_iff.2 (fun n => obliqueBracket_le_succ_ae ℱ M n)
  have hNonneg : ∀ᵐ ω ∂μ, ∀ n,
      0 ≤ obliqueBracket ℱ μ M n ω :=
    ae_all_iff.2 (fun n => obliqueBracket_nonneg_ae ℱ M n)
  filter_upwards [hAdjacent, hNonneg] with ω hAdjacent hNonneg
  refine ⟨?_, hNonneg⟩
  intro i j hij
  induction hij with
  | refl => exact le_rfl
  | @step j hij ih => exact ih.trans (hAdjacent j)

end ProSto.Martingales
