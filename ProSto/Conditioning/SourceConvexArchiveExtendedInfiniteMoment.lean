import ProSto.Conditioning.SourceConvexArchiveExtendedFiniteMomentBridge

/-! The extended dispersion genuinely includes every convex moment domain:
nonintegrability of phi(X) forces infinite normalized positive moment and
infinite dispersion, rather than a totalized zero Bochner expectation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexExtended_remainder_integrable_iff
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hi : Integrable X P) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    Integrable (fun ω => sourceConvexExtendedRemainder φ hφ (X ω)) P ↔
      Integrable (fun ω => φ (X ω)) P := by
  constructor
  · intro hr
    have ha : Integrable (fun ω => (sourceConvexExtendedSupport φ hφ).1*X ω+
        (sourceConvexExtendedSupport φ hφ).2) P :=
      (hi.const_mul _).add (integrable_const _)
    have he : (fun ω => sourceConvexExtendedRemainder φ hφ (X ω)+
        ((sourceConvexExtendedSupport φ hφ).1*X ω+(sourceConvexExtendedSupport φ hφ).2))=
        fun ω => φ (X ω) := by
      funext ω
      exact sub_add_cancel _ _
    exact he ▸ hr.add ha
  · exact sourceConvexExtended_remainder_integrable P X hi φ hφ

theorem sourceConvexExtended_infinite_dispersion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hi : Integrable X P) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ)
    (hInfinite : ¬Integrable (fun ω => φ (X ω)) P) :
    sourceConvexArchiveExtendedDispersion P X φ hφ=∞ := by
  have hm : AEStronglyMeasurable (fun ω => sourceConvexExtendedRemainder φ hφ (X ω)) P :=
    (sourceConvexExtended_remainder_continuous φ hφ).comp_aestronglyMeasurable hi.aestronglyMeasurable
  have hp : 0 ≤ᵐ[P] fun ω => sourceConvexExtendedRemainder φ hφ (X ω) :=
    Eventually.of_forall fun ω => sourceConvexExtended_remainder_nonnegative φ hφ (X ω)
  have ht : (∫⁻ ω,ENNReal.ofReal (sourceConvexExtendedRemainder φ hφ (X ω)) ∂P)=∞ := by
    by_contra hn
    exact hInfinite ((sourceConvexExtended_remainder_integrable_iff P X hi φ hφ).mp
      ((lintegral_ofReal_ne_top_iff_integrable hm hp).mp hn))
  unfold sourceConvexArchiveExtendedDispersion
  rw [ht,ENNReal.top_sub ENNReal.ofReal_ne_top]

theorem sourceConvexExtended_dispersion_domain_classification
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hi : Integrable X P) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    (Integrable (fun ω => φ (X ω)) P ∧
      sourceConvexArchiveExtendedDispersion P X φ hφ=ENNReal.ofReal (sourceConvexArchiveDispersion P X φ)) ∨
    (¬Integrable (fun ω => φ (X ω)) P ∧ sourceConvexArchiveExtendedDispersion P X φ hφ=∞) := by
  by_cases h : Integrable (fun ω => φ (X ω)) P
  · exact Or.inl ⟨h,sourceConvexExtended_finite_dispersion P X hi φ hφ h⟩
  · exact Or.inr ⟨h,sourceConvexExtended_infinite_dispersion P X hi φ hφ h⟩

end ProSto.Conditioning
