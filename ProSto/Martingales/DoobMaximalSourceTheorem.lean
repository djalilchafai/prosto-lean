import ProSto.Martingales.DoobMaximalSourceBoundedness

/-!
# Full original-premise source Doob maximal theorem

Source: `ch-martingales.tex:doobmaxineq`, lines 1490–1600. Source item (i),
finite/infinite item (ii), sharp norm bounds, and bounded/dominated Lᵖ
criterion are assembled from only the positive-submartingale premise.
Moments and infinite suprema are extended-valued; no moment-integrability,
finite supremum or layer-cake/Hölder contract is an extra premise.
The martingale variant of the final criterion is the separate public theorem
`doobSource_bounded_iff_real_absolute_supremum` in the preceding stage.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- Full source `doobmaxineq` for a positive submartingale, at every finite
and infinite horizon and every p>1. -/
theorem doobSource_full_maximal_inequality
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ) (hNonneg : ∀ n, 0 ≤ᵐ[μ] X n) :
    (∀ (n : ℕ) (r : ℝ), 0 < r →
      μ.real {ω | r ≤ doobFiniteMaximum X n ω} ≤
          (∫ ω, X n ω * Set.indicator {ω | r ≤ doobFiniteMaximum X n ω}
            (fun _ => (1 : ℝ)) ω ∂μ) / r ∧
        (∫ ω, X n ω * Set.indicator {ω | r ≤ doobFiniteMaximum X n ω}
            (fun _ => (1 : ℝ)) ω ∂μ) / r ≤ (∫ ω, X n ω ∂μ) / r) ∧
    ∀ p : ℝ, 1 < p →
      (∀ n : ℕ,
        (Finset.range (n + 1)).sup (fun k => ∫⁻ ω, ENNReal.ofReal (X k ω ^ p) ∂μ) ≤
            ∫⁻ ω, ENNReal.ofReal (doobFiniteMaximum X n ω ^ p) ∂μ ∧
        (∫⁻ ω, ENNReal.ofReal (doobFiniteMaximum X n ω ^ p) ∂μ) ≤
          ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ ∧
        eLpNorm (doobFiniteMaximum X n) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (p / (p - 1)) * eLpNorm (X n) (ENNReal.ofReal p) μ) ∧
      ((⨆ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) ≤
          ∫⁻ ω, doobSourceSupremum X ω ^ p ∂μ ∧
        (∫⁻ ω, doobSourceSupremum X ω ^ p ∂μ) ≤
          ENNReal.ofReal ((p / (p - 1)) ^ p) *
            ⨆ n, ∫⁻ ω, ENNReal.ofReal (X n ω ^ p) ∂μ) ∧
      ((⨆ n, eLpNorm (X n) (ENNReal.ofReal p) μ) ≤
          eLpNorm (doobSourceSupremum X) (ENNReal.ofReal p) μ ∧
        eLpNorm (doobSourceSupremum X) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (p / (p - 1)) * ⨆ n, eLpNorm (X n) (ENNReal.ofReal p) μ) ∧
      ((∃ C : ℝ≥0, ∀ n, eLpNorm (X n) (ENNReal.ofReal p) μ ≤ C) ↔
        (∀ᵐ ω ∂μ, doobSourceSupremum (fun n ω => |X n ω|) ω < ∞) ∧
        MemLp (fun ω => ⨆ n, |X n ω|) (ENNReal.ofReal p) μ) := by
  refine ⟨fun n r hr => doobSource_finite_probability_bounds μ ℱ X hX hNonneg n r hr, ?_⟩
  intro p hp
  refine ⟨?_, doobSource_infinite_moment_bounds μ ℱ X hX hNonneg p hp,
    doobSource_infinite_norm_bounds μ ℱ X hX hNonneg p hp,
    doobSource_bounded_iff_real_absolute_supremum μ ℱ X (Or.inr ⟨hX, hNonneg⟩) p hp⟩
  intro n
  obtain ⟨hLower, hUpper⟩ := doobSource_finite_moment_bounds μ ℱ X hX hNonneg n p hp
  exact ⟨hLower, hUpper, doobSource_finite_norm_bound μ ℱ X hX hNonneg n p hp⟩

end ProSto.Martingales
