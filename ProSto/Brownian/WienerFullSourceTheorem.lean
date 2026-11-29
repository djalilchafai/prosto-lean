import ProSto.Brownian.WienerSourceSpecification
import ProSto.Brownian.WienerSourceFiniteCylinderSigma
import ProSto.Brownian.WienerSourceTransfer

/-! All three clauses of the original Wiener-space theorem. The literal
heat kernel and strict-positive real rectangle integrals specify the unique
probability; the canonical coordinates are Brownian; arbitrary original
Brownian models transfer to the actual continuous path space. Bounded
measurable tests include every bounded cylindrical source test. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem wiener_full_source_theorem
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → Fin d → ℝ)
    (hB : IsSourceFilteredBrownian d P F B) (Φ : SourceWienerPath d → ℝ)
    (hΦ : Measurable Φ) (M : ℝ) (hbound : ∀ w, |Φ w|≤M) :
    MeasurableSpace.generateFrom (sourceWienerFiniteCylinders d)=
      (inferInstance : MeasurableSpace (SourceWienerPath d)) ∧
    (∃! μ : Measure (SourceWienerPath d), IsProbabilityMeasure μ ∧ SourceWienerRectangleSpecification d μ) ∧
    IsSourceFilteredBrownian d (sourceWienerMeasure d) (sourceWienerFiltration d) (sourceWienerEvaluation d) ∧
    ∃ X : Ω → SourceWienerPath d, Measurable X ∧
      (∀ᵐ ω ∂P, ∀ t, X ω t=B t ω) ∧ HasLaw X (sourceWienerMeasure d) P ∧
      Integrable Φ (sourceWienerMeasure d) ∧ Integrable (Φ ∘ X) P ∧
      (∫ ω, Φ (X ω) ∂P)=∫ w, Φ w ∂sourceWienerMeasure d := by
  obtain ⟨X,hmX,hX,hLaw⟩ := sourceBrownian_continuous_path_hasLaw P F B hB
  have hint : Integrable Φ (sourceWienerMeasure d) := Integrable.of_bound hΦ.aestronglyMeasurable M
    (Filter.Eventually.of_forall (fun w => by simpa only [Real.norm_eq_abs] using hbound w))
  exact ⟨sourceWiener_finite_cylinders_generate d,sourceWienerMeasure_exists_unique d,
    sourceWiener_canonical_Brownian d,X,hmX,hX,hLaw,hint,hLaw.integrable_comp hint,
    hLaw.integral_comp hΦ.aestronglyMeasurable⟩

end ProSto.Brownian
