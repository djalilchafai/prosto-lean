import ProSto.Brownian.QuadraticVariationErrorMemLp
import ProSto.Brownian.QuadraticVariationSecondMomentToL2
import ProSto.Brownian.QuadraticVariationAlmostSureSubsequence

/-!
# Almost-sure subsequence of quadratic-variation partitions

Source: `ch-brownien.tex`, proof of `bmvar`, items (i)–(ii), lines 536–561.
This wrapper follows the source argument: the centered second-moment limit,
then `L²` convergence and an almost-surely convergent subsequence. It also
records that the selected meshes still tend to zero. The later total-variation
argument is not part of this module.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal

namespace ProSto.Brownian

/-- Starting from the finite Gaussian-increment hypotheses used for the
second-moment estimate, select partitions whose quadratic-variation sums
converge almost surely to the interval length, with mesh still tending to
zero. This is precisely the subsequence assertion used in `bmvar` (ii). -/
theorem exists_quadratic_variation_ae_subsequence
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hProbability : IsProbabilityMeasure P)
    (increment : ℕ → ℕ → Ω → ℝ)
    (dt : ℕ → ℕ → ℝ) (numSteps : ℕ → ℕ)
    (u v : ℝ) (mesh : ℕ → ℝ)
    (hIndependent : ∀ n m,
      iIndepFun (fun i : Fin m => increment n i) P)
    (hStepNonneg : ∀ n i, i ∈ Finset.range (numSteps n) → 0 ≤ dt n i)
    (hStepLaw : ∀ n i, i ∈ Finset.range (numSteps n) →
      HasLaw (increment n i) (gaussianReal 0 (dt n i).toNNReal) P)
    (hLength : ∀ n,
      (∑ i ∈ Finset.range (numSteps n), dt n i) = v - u)
    (hStepBound : ∀ n i, i ∈ Finset.range (numSteps n) → dt n i ≤ mesh n)
    (hMeshTendsto : Tendsto mesh atTop (𝓝 0)) :
    ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
      (∀ᵐ ω ∂P, Tendsto
        (fun k => ∑ i ∈ Finset.range (numSteps (subsequence k)),
          |increment (subsequence k) i ω| ^ 2)
        atTop (𝓝 (v - u))) ∧
      Tendsto (fun k => mesh (subsequence k)) atTop (𝓝 0) := by
  have hErrorMemLp : ∀ n, MemLp
      (fun ω => (∑ i ∈ Finset.range (numSteps n), |increment n i ω| ^ 2) - (v - u))
      (2 : ℝ≥0∞) P := by
    intro n
    exact quadratic_variation_error_memLp_two
      (fun i ω => increment n i ω) (dt n) (numSteps n) hProbability
      (hIndependent n) (fun i hi => hStepLaw n i hi) u v
  have hL2 : Tendsto (fun n => eLpNorm
      (fun ω => (∑ i ∈ Finset.range (numSteps n), |increment n i ω| ^ 2) - (v - u))
      (2 : ℝ≥0∞) P) atTop (𝓝 0) :=
    quadratic_variation_error_eLpNorm_tendsto hProbability increment dt numSteps
      u v mesh hIndependent hStepNonneg hStepLaw hLength hStepBound hMeshTendsto
      hErrorMemLp
  obtain ⟨subsequence, hStrict, hAE⟩ :=
    quadratic_variation_error_ae_subsequence increment numSteps u v hL2
  refine ⟨subsequence, hStrict, hAE, ?_⟩
  exact quadratic_variation_subsequence_mesh_tendsto_zero hMeshTendsto hStrict

end ProSto.Brownian
