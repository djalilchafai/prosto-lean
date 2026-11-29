import ProSto.Martingales.DoobBracketCompensatedSquareMartingale
import ProSto.Martingales.DoobBracketMonotone

/-!
# Partiel ProSto 2024-2025, exercise 3: the standing model

Source: `partiel-prosto-2024-2025.tex`, lines 173-179: "Soit `(M_n)` une martingale de carré
intégrable, pour la filtration `(F_n)`, et `(⟨M⟩_n)` son processus croissant."

The increasing process is the accepted `obliqueBracket ℱ μ M`, whose value at `n` is
`∑_{k<n} E((M_{k+1}-M_k)² | ℱ_k)` (the source's `∑_{k=1}^n E((ΔM)_k² | ℱ_{k-1})`).
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Martingales

/-- Exercise 3, standing model (lines 173-179): for a square-integrable martingale `M` of the
filtration `ℱ`, its increasing process `⟨M⟩` satisfies `⟨M⟩_0 = 0`, it is predictable
(`⟨M⟩_{n+1}` is `ℱ_n`-measurable), nonnegative and nondecreasing almost surely, and
`M² - ⟨M⟩ - M_0²` is a martingale (Doob decomposition of the submartingale `M²`). -/
theorem source_exam2425_bracket_preamble {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) :
    obliqueBracket ℱ μ M 0 = 0 ∧
    (∀ n, StronglyMeasurable[ℱ n] (obliqueBracket ℱ μ M (n + 1))) ∧
    (∀ᵐ ω ∂μ, Monotone (fun n => obliqueBracket ℱ μ M n ω) ∧ ∀ n, 0 ≤ obliqueBracket ℱ μ M n ω) ∧
    Martingale (fun n ω => M n ω ^ 2 - obliqueBracket ℱ μ M n ω - M 0 ω ^ 2) ℱ μ := by
  refine ⟨by simp [obliqueBracket], fun n => ?_, obliqueBracket_increasing_and_nonneg_ae ℱ M,
    martingale_obliqueBracketCompensatedSquare ℱ M hM hL2⟩
  rw [obliqueBracket]
  refine Finset.stronglyMeasurable_sum _ fun k hk => ?_
  exact stronglyMeasurable_condExp.mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

end ProSto.Martingales
