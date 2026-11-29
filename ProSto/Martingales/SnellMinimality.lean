import ProSto.Martingales.SnellFiniteHorizonRecurrence

/-!
# Minimality of the finite-horizon Snell envelope

Source: `ch-martingales.tex`, theorem `snell`, item (ii), proof lines
1009–1019. Starting from `Z_N ≥ X_N = Y_N`, the proof goes backwards. The
supermartingale inequality for `Z` and monotonicity of conditional expectation
transfer `Z_n ≥ Y_n` to the next earlier coordinate; the obstacle bound
`Z_n ≥ X_n` and the defining maximum for `Y` finish the step.
-/

open MeasureTheory
open scoped MeasureTheory

namespace ProSto.Martingales

/-- A supermartingale majorant dominates the backward Snell recursion at every
time up to the finite horizon. This is item (ii) of the source proof. -/
theorem snellBackwardValue_le_supermartingale_majorant
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X Z : ℕ → Ω → ℝ) (N : ℕ)
    (hXint : ∀ n, n ≤ N → Integrable (X n) μ)
    (hZint : ∀ n, n ≤ N → Integrable (Z n) μ)
    (hZstep : ∀ n, n < N → μ[Z (n + 1) | ℱ n] ≤ᵐ[μ] Z n)
    (hZX : ∀ n, n ≤ N → X n ≤ᵐ[μ] Z n) :
    ∀ n, n ≤ N → snellBackwardValue μ ℱ X N n ≤ᵐ[μ] Z n := by
  have hYint := snellBackwardValue_integrable μ ℱ X N hXint
  have hbackward : ∀ k n, n ≤ N → N - n = k →
      snellBackwardValue μ ℱ X N n ≤ᵐ[μ] Z n := by
    intro k
    induction k with
    | zero =>
        intro n hn hdiff
        have hEq : n = N := by omega
        subst n
        rw [snellBackwardValue_eq_after μ ℱ X N N le_rfl]
        exact hZX N le_rfl
    | succ k ih =>
        intro n hn hdiff
        have hnlt : n < N := by omega
        have hnextLe : n + 1 ≤ N := by omega
        have hnextDiff : N - (n + 1) = k := by omega
        have hnext := ih (n + 1) hnextLe hnextDiff
        have hcondMono :
            μ[snellBackwardValue μ ℱ X N (n + 1) | ℱ n] ≤ᵐ[μ]
              μ[Z (n + 1) | ℱ n] :=
          condExp_mono (hYint (n + 1)) (hZint (n + 1) hnextLe)
            hnext
        have hstep := hZstep n hnlt
        rw [snellBackwardValue_eq_before μ ℱ X N n hnlt]
        filter_upwards [hcondMono, hstep, hZX n hn] with ω hmono hstep hZX
        exact max_le hZX (hmono.trans hstep)
  intro n hn
  exact hbackward (N - n) n hn rfl

end ProSto.Martingales
