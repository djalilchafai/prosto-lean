import ProSto.Brownian.QuadraticVariationVarianceLimit
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Almost-sure subsequence for quadratic variation

Source: `ch-brownien.tex`, proof of `bmvar`, item (ii), lines 548–561.

The course invokes the standard implication from convergence in second moment
to convergence in probability, followed by extraction of an almost-surely
convergent subsequence. This file formalizes the extraction step for the
quadratic-variation errors. It does not yet derive the required L² convergence
from the integral estimate in `QuadraticVariationVarianceLimit`.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace ProSto.Brownian

/-- If the centered quadratic-variation errors tend to zero in `L²`, a
strictly increasing subsequence converges to zero almost surely. -/
theorem quadratic_variation_error_ae_subsequence
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (increment : ℕ → ℕ → Ω → ℝ) (numSteps : ℕ → ℕ) (u v : ℝ)
    (hL2 : Tendsto
      (fun n => eLpNorm
        (fun ω => (∑ i ∈ Finset.range (numSteps n), |increment n i ω| ^ 2) - (v - u))
        (2 : ℝ≥0∞) P)
      atTop (𝓝 0)) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
      ∀ᵐ ω ∂P, Tendsto
        (fun k => ∑ i ∈ Finset.range (numSteps (subsequence k)),
          |increment (subsequence k) i ω| ^ 2)
        atTop (𝓝 (v - u)) := by
  have hInMeasure : TendstoInMeasure P
      (fun n ω => ∑ i ∈ Finset.range (numSteps n), |increment n i ω| ^ 2)
      atTop (fun _ => v - u) := by
    exact tendstoInMeasure_of_tendsto_eLpNorm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) hL2
  obtain ⟨subsequence, hStrict, hAE⟩ := hInMeasure.exists_seq_tendsto_ae
  refine ⟨subsequence, hStrict, hAE.mono ?_⟩
  intro ω hω
  exact hω

/-- Combining an almost-sure subsequence with meshes tending to zero preserves
the mesh limit. This records the mesh part of the course's selected sequence. -/
theorem quadratic_variation_subsequence_mesh_tendsto_zero
    {mesh : ℕ → ℝ} (hMesh : Tendsto mesh atTop (𝓝 0))
    {subsequence : ℕ → ℕ} (hStrict : StrictMono subsequence) :
    Tendsto (fun k => mesh (subsequence k)) atTop (𝓝 0) :=
  hMesh.comp hStrict.tendsto_atTop

end ProSto.Brownian
