import ProSto.Martingales.PredictableTransformMartingale
import ProSto.Martingales.PredictableTransformSubmartingale
import ProSto.Martingales.TransformSupermartingale

/-! All four independent clauses of `marpon`, ch-martingales.tex:348–393.
The shared transform is the source finite sum over 1,…,n; no martingale
hypothesis is imposed on the adaptedness clause. -/

open MeasureTheory

namespace ProSto.Martingales

/-- The source lemma, retaining independent antecedents for its four items. -/
theorem predictableTransform_source_lemma
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (H X : ℕ → Ω → ℝ) :
    (Adapted ℱ H → Adapted ℱ X → Adapted ℱ (discreteTransform H X)) ∧
    (IsStronglyPredictable ℱ H →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n ω, ‖H n ω‖ ≤ C) →
      Martingale X ℱ μ → Martingale (discreteTransform H X) ℱ μ) ∧
    (IsStronglyPredictable ℱ H →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n ω, ‖H n ω‖ ≤ C) →
      (∀ n ω, 0 ≤ H n ω) →
      Supermartingale X ℱ μ → Supermartingale (discreteTransform H X) ℱ μ) ∧
    (IsStronglyPredictable ℱ H →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ n ω, ‖H n ω‖ ≤ C) →
      (∀ n ω, 0 ≤ H n ω) →
      Submartingale X ℱ μ → Submartingale (discreteTransform H X) ℱ μ) := by
  refine ⟨discreteTransform_adapted ℱ H X, ?_, ?_, ?_⟩
  · exact predictable_bounded_transform_is_martingale μ ℱ H X
  · intro hH hBound hNonneg hX
    obtain ⟨C, _, hC⟩ := hBound
    exact discreteTransform_supermartingale μ ℱ H X hX
      (fun n => (hH.measurable_add_one n).measurable)
      (fun n ω => hNonneg (n + 1) ω) C (fun n ω => hC (n + 1) ω)
  · exact predictable_bounded_positive_transform_is_submartingale μ ℱ H X

end ProSto.Martingales
