import ProSto.Martingales.L2BoundedSourceBracketIdentity

/-!
# Full original-premise `martborL2`

Source: `ch-martingales.tex:martborL2`, lines 1602–1671. All conclusions,
including the L¹ corollary and terminal bracket energy identity, follow from
the real martingale and finite uniform second moments alone. The source
orthogonal-increment/Hilbert-completion, Doob-tail/Fatou-Cauchy,
uniqueness-in-probability and bracket-MCT stages are used; no later Lᵖ or
positive-supermartingale convergence theorem enters the dependency chain.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProSto.Martingales

/-- The full theorem `martborL2`, including the integrability needed to give
the terminal bracket and all real integrals their source meaning. -/
theorem l2Bounded_martingale_full_source_theorem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) < ∞) :
    ∃ L : Ω → ℝ, MemLp L 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (M n - L) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0) ∧
      (∫ ω, M 0 ω ∂μ) = ∫ ω, L ω ∂μ ∧
      ENNRealMemL1 μ (obliqueBracketInfinity (μ := μ) ℱ M) ∧
      (∫ ω, M 0 ω ^ 2 ∂μ) = (∫ ω, L ω ^ 2 ∂μ) -
        ∫ ω, (obliqueBracketInfinity (μ := μ) ℱ M ω).toReal ∂μ := by
  obtain ⟨L, hL, hAE, hL2, hL1, hExpect, hMoment⟩ :=
    l2Bounded_martingale_source_convergence ℱ M hM hBound
  obtain ⟨hBracket, hEnergy⟩ :=
    l2Source_bracket_energy_identity_of_second_moments_tendsto ℱ M hM hBound L hMoment
  exact ⟨L, hL, hAE, hL2, hL1, hExpect, hBracket, hEnergy⟩

end ProSto.Martingales
