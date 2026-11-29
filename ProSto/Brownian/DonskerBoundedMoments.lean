import ProSto.Basics.ArchivedL4CenteredMoments

/-! Actual second and fourth moments from a genuine pointwise bound.
These are applied only to constructed bounded truncations, not imposed on
the original finite-variance increments. -/
open MeasureTheory ProbabilityTheory Filter ProSto.Basics
open scoped ENNReal
noncomputable section
namespace ProSto.Brownian

theorem donsker_bounded_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → ℝ) (hm : Measurable Y)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ ω, |Y ω| ≤ B) :
    MemLp Y 4 P ∧ (∫ ω, (Y ω)^2 ∂P) ≤ B^2 ∧ (∫ ω, (Y ω)^4 ∂P) ≤ B^4 := by
  have hLp : MemLp Y 4 P := MemLp.of_bound hm.aestronglyMeasurable B
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hB ω)
  have h2 (ω : Ω) : (Y ω)^2 ≤ B^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (Y ω)) hB0).mpr (hB ω)
  have h4 (ω : Ω) : (Y ω)^4 ≤ B^4 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg (Y ω)) (h2 ω) 2
  refine ⟨hLp, ?_, ?_⟩
  · have hh := integral_mono (archivedL4Centered_integrable_pow hLp 2 (by norm_num))
      (integrable_const (B^2)) h2
    simpa using hh
  · have hh := integral_mono (archivedL4Centered_integrable_pow hLp 4 (by norm_num))
      (integrable_const (B^4)) h4
    simpa using hh

end ProSto.Brownian
