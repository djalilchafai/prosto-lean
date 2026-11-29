import ProSto.Martingales.DoobKrickebergConvergence
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# L¹ boundedness and Fatou in `martborLp`

Source: `ch-martingales.tex:martborLp`, lines 1961–1966. Uniform Lᵖ
boundedness is first lowered to L¹, the source Krickeberg theorem supplies
an integrable AE limit, and Fatou upgrades that limit to Lᵖ. The bound is
expressed as a uniform finite Lᵖ norm, equivalent to the source uniform
finite pth-moment bound; no limit or convergence is assumed.
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace ProSto.Martingales

/-- First source step, for any submartingale bounded in Lᵖ, p>1. -/
theorem lpBounded_submartingale_source_ae_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Submartingale M ℱ μ)
    (p : ℝ) (hp : 1 < p)
    (hBound : ∃ C : ℝ≥0, ∀ n, eLpNorm (M n) (ENNReal.ofReal p) μ ≤ C) :
    ∃ L : Ω → ℝ, Integrable L μ ∧ MemLp L (ENNReal.ofReal p) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) := by
  obtain ⟨C, hC⟩ := hBound
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hL1Bound : BddAbove (Set.range fun n => ∫ ω, |M n ω| ∂μ) := by
    refine ⟨(C : ℝ), ?_⟩
    rintro r ⟨n, rfl⟩
    have hNorm : ENNReal.ofReal (∫ ω, |M n ω| ∂μ) = eLpNorm (M n) 1 μ := by
      rw [eLpNorm_one_eq_lintegral_enorm (hM.integrable n).aestronglyMeasurable]
      simpa [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_enorm (hM.integrable n)
    apply (ENNReal.ofReal_le_ofReal_iff C.property).mp
    rw [hNorm]
    exact (eLpNorm_le_eLpNorm_of_exponent_le hp1).trans (by simpa using hC n)
  obtain ⟨L, hL, hAE, _hIff⟩ :=
    submartingale_L1_bounded_source_convergence ℱ M hM hL1Bound
  have hFatou : eLpNorm L (ENNReal.ofReal p) μ ≤ C :=
    Lp.eLpNorm_le_of_ae_tendsto (Filter.Eventually.of_forall hC)
      (fun n => (hM.integrable n).aestronglyMeasurable) hL.aestronglyMeasurable hAE
  exact ⟨L, hL, lt_of_le_of_lt hFatou ENNReal.coe_lt_top, hAE⟩

end ProSto.Martingales
