import ProSto.Martingales.DoobPositiveExponentialTransform

/-!
# Statement of the positive-supermartingale theorem (`doobsurmartpos`)

Source: `ch-martingales.tex`, theorem `doobsurmartpos`, lines 1716–1727, and
the summary sentence on line 1729.  The commented line 1720 is not used.

Thin source-facing endpoints over the accepted assembly
`ProSto.Martingales.positiveSupermartingale_source_convergence`.
The process is an arbitrary real supermartingale on the original probability
space, almost surely nonnegative ("positive" in the French sense).
-/

open Filter MeasureTheory
open scoped Topology ProbabilityTheory ENNReal

namespace ProSto.Martingales

/-- `doobsurmartpos`, items (i), (ii), (iii).
(i) there is `X∞ ≥ 0`, `X∞ ∈ L¹`, with `Xₙ → X∞` a.s.;
(ii) for every `n`, `E(X∞ | ℱₙ) ≤ Xₙ`, hence `E(X∞) ≤ E(Xₙ)`;
(iii) `Xₙ → X∞` in `L¹` iff `(Xₙ)` is uniformly integrable. -/
theorem source_positive_supermartingale_theorem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ)
    (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n) :
    ∃ Xinf : Ω → ℝ,
      -- (i)
      (0 ≤ᵐ[μ] Xinf) ∧ MemLp Xinf 1 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Xinf ω))) ∧
      -- (ii)
      (∀ n, μ[Xinf | ℱ n] ≤ᵐ[μ] X n) ∧
      (∀ n, (∫ ω, Xinf ω ∂μ) ≤ ∫ ω, X n ω ∂μ) ∧
      -- (iii)
      (Tendsto (fun n => eLpNorm (X n - Xinf) 1 μ) atTop (𝓝 0) ↔
        UniformIntegrable X 1 μ) := by
  obtain ⟨L, hL0, hLint, hconv, hcond, hexp, hiff⟩ :=
    positiveSupermartingale_source_convergence ℱ X hX hXpositive
  exact ⟨L, hL0, memLp_one_iff_integrable.mpr hLint, hconv, hcond, hexp, hiff⟩

/-- Line 1729: "positive random sequences decreasing in mean of this type
converge".  A positive supermartingale has nonincreasing expectations and
converges almost surely (to an integrable, finite limit). -/
theorem source_positive_supermartingale_decreasing_in_mean_converges
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ)
    (hXpositive : ∀ n, 0 ≤ᵐ[μ] X n) :
    Antitone (fun n => ∫ ω, X n ω ∂μ) ∧
      ∃ Xinf : Ω → ℝ, Integrable Xinf μ ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Xinf ω)) := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · simpa using hX.setIntegral_le hij MeasurableSet.univ
  · obtain ⟨L, _, hLint, hconv, _⟩ :=
      positiveSupermartingale_source_convergence ℱ X hX hXpositive
    exact ⟨L, hLint, hconv⟩

end ProSto.Martingales
