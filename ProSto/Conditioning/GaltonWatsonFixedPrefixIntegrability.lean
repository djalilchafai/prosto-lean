import ProSto.Conditioning.GaltonWatsonRecursivePopulation
import ProSto.Conditioning.GaltonWatsonOffspringMarginals

/-! A fixed finite prefix of one offspring row is integrable whenever the
offspring law has finite first moment. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

theorem galtonWatson_fixed_prefix_integrable
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ) (n z : ℕ) :
    Integrable (fun ω : GaltonWatsonOffspringArray =>
      (galtonWatsonRowPrefixSum z n ω : ℝ)) (galtonWatsonOffspringArrayLaw μ) := by
  let P := galtonWatsonOffspringArrayLaw μ
  let f : ℕ → ℝ := fun k => (k : ℝ)
  have hfcoord (k : ℕ) : Integrable (fun ω : GaltonWatsonOffspringArray =>
      f (ω n k)) P := by
    have hm : Measure.map (fun ω : GaltonWatsonOffspringArray => ω n k) P = μ :=
      galtonWatson_scalar_coordinate_law μ n k
    have hmap : Integrable f (Measure.map (fun ω : GaltonWatsonOffspringArray => ω n k) P) := by
      rw [hm]
      exact hμ
    exact hmap.comp_measurable ((measurable_pi_apply k).comp (measurable_pi_apply n))
  have hsum := integrable_finset_sum (Finset.range z) (fun k _ => hfcoord k)
  have heq : (fun ω : GaltonWatsonOffspringArray =>
      (galtonWatsonRowPrefixSum z n ω : ℝ)) =
      fun ω => ∑ k ∈ Finset.range z, f (ω n k) := by
    funext ω
    simp [galtonWatsonRowPrefixSum, f, Nat.cast_sum]
  rw [heq]
  exact hsum

end ProSto.Conditioning
