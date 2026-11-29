import ProSto.Martingales.DoobStoppedProcess

/-!
# Expectation at a bounded stopping time

Source: `ch-martingales.tex`, proof of Doob's stopping theorem, item (ii)(a),
lines 650–663. The course takes `N` with `T ≤ N` almost surely, applies item
(i) to the stopped martingale, and then uses equality of its expectations at
times `0` and `N`. The Lean stopping time is finite-valued as in
`DoobStoppedProcess.lean`; the bound here is almost sure, matching the source.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- For a stopping time bounded almost surely by `N`, the stopped terminal
value is integrable and has the same integral as the initial value. The proof
uses the stopped martingale and its time-zero/time-`N` integral identity. -/
theorem bounded_stopping_integral_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (T : Ω → ℕ)
    (hT : ∀ n, MeasurableSet[ℱ n] {ω | T ω ≤ n})
    (N : ℕ)
    (hT_bound : ∀ᵐ ω ∂μ, T ω ≤ N) :
    Integrable (fun ω => M (T ω) ω) μ ∧
      (∫ ω, M (T ω) ω ∂μ) = ∫ ω, M 0 ω ∂μ := by
  let Y : ℕ → Ω → ℝ := fun n ω => stoppedAt M T n ω
  have hY : Martingale Y ℱ μ :=
    stopped_martingale_of_stoppingTime μ ℱ M hM T hT
  have hterminal_eq : Y N =ᵐ[μ] fun ω => M (T ω) ω := by
    filter_upwards [hT_bound] with ω hω
    simp [Y, stoppedAt, Nat.min_eq_right hω]
  have hterminal_integrable : Integrable (fun ω => M (T ω) ω) μ :=
    (hY.integrable N).congr hterminal_eq
  have hY_expectation : (∫ ω, Y N ω ∂μ) = ∫ ω, Y 0 ω ∂μ := by
    have hset := hY.setIntegral_eq (show 0 ≤ N by omega)
      (s := Set.univ) MeasurableSet.univ
    simpa only [setIntegral_univ] using hset.symm
  have hinitial_eq : (fun ω => Y 0 ω) = fun ω => M 0 ω := by
    funext ω
    simp [Y, stoppedAt]
  refine ⟨hterminal_integrable, ?_⟩
  calc
    (∫ ω, M (T ω) ω ∂μ) = ∫ ω, Y N ω ∂μ := integral_congr_ae hterminal_eq.symm
    _ = ∫ ω, Y 0 ω ∂μ := hY_expectation
    _ = ∫ ω, M 0 ω ∂μ := by rw [← hinitial_eq]

end ProSto.Martingales
