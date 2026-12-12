import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Almost-sure convergence, L¹ convergence, and uniform integrability

Source: the final sentence of the proof of `doobsurmartpos`,
`ch-martingales.tex:1822–1824`.  The process-specific argument has already
established almost-sure convergence.  This file proves the stated equivalence
for an arbitrary sequence of integrable real functions on a finite measure
space, using Mathlib's probability-theory `UniformIntegrable` predicate.
In the forward implication it uses the course-relevant Vitali theorem
`tendsto_Lp_finite_of_tendsto_ae`; the converse uses
`unifIntegrable_of_tendsto_Lp` and derives the required uniform L¹ bound
from L¹ convergence.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProSto.Martingales

/-- Under almost-sure convergence, convergence in L¹ is equivalent to the
standard probability-theory uniform-integrability predicate.  The result is
independent of any martingale or supermartingale structure. -/
theorem tendsto_L1_iff_uniformIntegrable_of_ae_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ]
    (X : ℕ → Ω → ℝ) (Xlim : Ω → ℝ)
    (hX : ∀ n, MemLp (X n) 1 μ) (hXlim : MemLp Xlim 1 μ)
    (hAE : ∀ᵐ ω ∂μ,
      Tendsto (fun n => X n ω) atTop (𝓝 (Xlim ω))) :
    Tendsto (fun n => eLpNorm (X n - Xlim) 1 μ) atTop (𝓝 0) ↔
      UniformIntegrable X 1 μ := by
  constructor
  · intro hL1
    have hUnif : UnifIntegrable X 1 μ :=
      unifIntegrable_of_tendsto_Lp (by norm_num) (by simp) hX hXlim hL1
    have hDiffRealTendsto : Tendsto
        (fun n => (eLpNorm (X n - Xlim) 1 μ).toReal) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
    obtain ⟨B, hB⟩ := hDiffRealTendsto.isBoundedUnder_le.bddAbove_range
    let B' : ℝ := max B (0 : ℝ)
    have hDiffBound (n : ℕ) :
        eLpNorm (X n - Xlim) 1 μ ≤ ENNReal.ofReal B' := by
      have hfinite : eLpNorm (X n - Xlim) 1 μ < ∞ :=
        (hX n).sub hXlim |>.eLpNorm_lt_top
      have hreal : (eLpNorm (X n - Xlim) 1 μ).toReal ≤ B' :=
        le_trans (hB (Set.mem_range_self n)) (le_max_left B (0 : ℝ))
      rw [← ENNReal.ofReal_toReal hfinite.ne]
      exact ENNReal.ofReal_le_ofReal hreal
    have hB'nonneg : (0 : ℝ) ≤ B' := le_max_right B (0 : ℝ)
    let C : NNReal := B'.toNNReal + (eLpNorm Xlim 1 μ).toNNReal
    have hXBound (n : ℕ) : eLpNorm (X n) 1 μ ≤
        eLpNorm (X n - Xlim) 1 μ + eLpNorm Xlim 1 μ := by
      have hfun : X n = (X n - Xlim) + Xlim := by
        funext ω
        change X n ω = (X n ω - Xlim ω) + Xlim ω
        ring
      calc
        eLpNorm (X n) 1 μ = eLpNorm ((X n - Xlim) + Xlim) 1 μ :=
          congrArg (fun f : Ω → ℝ => eLpNorm f 1 μ) hfun
        _ ≤ eLpNorm (X n - Xlim) 1 μ + eLpNorm Xlim 1 μ :=
          eLpNorm_add_le (by norm_num)
    have hXBound' (n : ℕ) : eLpNorm (X n) 1 μ ≤ (C : ℝ≥0∞) := by
      calc
        eLpNorm (X n) 1 μ ≤ eLpNorm (X n - Xlim) 1 μ + eLpNorm Xlim 1 μ := hXBound n
        _ ≤ ENNReal.ofReal B' + eLpNorm Xlim 1 μ := add_le_add (hDiffBound n) le_rfl
        _ = (C : ℝ≥0∞) := by
          rw [ENNReal.ofReal_eq_coe_nnreal hB'nonneg, ENNReal.coe_add,
            ENNReal.coe_toNNReal (hXlim.eLpNorm_lt_top.ne)]
          simp [Real.toNNReal, max_eq_left hB'nonneg]
    exact ⟨hUnif, (iSup_le hXBound').trans_lt ENNReal.coe_lt_top⟩
  · intro hUI
    exact tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by simp)
      (fun n => (hX n).aestronglyMeasurable) hXlim hUI.unifIntegrable hAE

end ProSto.Martingales
