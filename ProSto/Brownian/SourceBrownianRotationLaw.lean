import ProSto.Brownian.SourceWienerFullMeasureRestriction
import ProSto.Brownian.EnglishBrownianInitialSourceResolution
import ProSto.Gaussian.MaxwellOriginalLawRecovery

/-! Orthogonal invariance of the whole zero-start Brownian law in every
finite spatial dimension, as used in the comparison with the simple walk. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section

namespace ProSto.Brownian

/-- An Euclidean orthogonal map written in the course's real coordinate space. -/
def sourceBrownianRotation {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.trans
    (U.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)))

theorem source_brownian_rotated_increment_law {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (v : ℝ≥0) :
    HasLaw (sourceBrownianRotation U) (sourceBrownianGaussian d v) (sourceBrownianGaussian d v) := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have h : (ProSto.Gaussian.maxwellGaussianProductEuclidean d v).map U =
      ProSto.Gaussian.maxwellGaussianProductEuclidean d v :=
    ProSto.Gaussian.maxwell_gaussian_product_invariant d v U
  refine ⟨(sourceBrownianRotation U).continuous.measurable.aemeasurable,?_⟩
  apply e.map_measurableEquiv_injective
  rw [Measure.map_map e.measurable (sourceBrownianRotation U).continuous.measurable]
  change (sourceBrownianGaussian d v).map (U ∘ WithLp.toLp 2) = _
  rw [←Measure.map_map U.continuous.measurable (by fun_prop)]
  exact h

theorem source_brownian_rotation_path_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    let R := sourceBrownianRotation U
    let C := fun t ω => R (B t ω)
    IsFrenchSourceBrownian d P C ∧
    ∃ X Y : Ω → SourceWienerPath d, Measurable X ∧ Measurable Y ∧
      (∀ᵐ ω ∂P, ∀ t, X ω t = B t ω) ∧ (∀ᵐ ω ∂P, ∀ t, Y ω t = C t ω) ∧ IdentDistrib X Y P P := by
  intro R C
  have he (s t : ℝ≥0) (ω) : C t ω - C s ω = R (B t ω-B s ω) := (R.map_sub _ _).symm
  have hC : IsEnglishSourceBrownian d P C := by
    refine ⟨fun t => R.continuous.measurable.comp (hB.measurable t),?_,?_,?_⟩
    · exact hB.continuous_ae.mono (fun ω hω => R.continuous.comp hω)
    · intro n u hu hsu
      simpa only [he,Function.comp_def] using (hB.independent n u hu hsu).comp
        (fun _ => R) (fun _ => R.continuous.measurable)
    · intro s t hst
      simpa only [he,Function.comp_def] using
        (source_brownian_rotated_increment_law U (t-s)).comp (hB.increment_law s t hst)
  have hz : ∀ᵐ ω ∂P, C 0 ω = 0 := h0.mono fun ω hw => (congrArg R hw).trans R.map_zero
  have hf := hC.isFrench_of_deterministic_initial 0 hz
  exact ⟨hf,source_wiener_original_processes_identDistrib
    (hB.isFrench_of_deterministic_initial 0 h0) h0 hf hz⟩

end ProSto.Brownian
