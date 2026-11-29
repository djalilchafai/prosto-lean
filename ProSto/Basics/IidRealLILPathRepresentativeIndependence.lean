import ProSto.Basics.IidRealLILScalarPathRepresentative

/-! Independence of a measurable continuous-path representative. Its
coordinates agree AE with the actual path, so it is measurable in the null
augmentation of the actual path field. Independence transfers through that
augmentation; no equality of raw sigma algebras is asserted.
-/

open MeasureTheory ProbabilityTheory ProSto.Brownian
open scoped NNReal

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_path_representative_independence {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ≥0 → ℝ) (Y : Ω → C(ℝ≥0, ℝ))
    (hmY : Measurable Y) (he : ∀ t, ∀ᵐ ω ∂P, Y ω t = X ω t)
    (m₂ : MeasurableSpace Ω) (hi : Indep (MeasurableSpace.comap X inferInstance) m₂ P) :
    Indep (MeasurableSpace.comap Y inferInstance) m₂ P := by
  let mX := MeasurableSpace.comap X inferInstance
  let mY := @brownianNullAugmentedField Ω mΩ P mX
  have hYm : @Measurable Ω C(ℝ≥0, ℝ) mY inferInstance Y := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    have hx : @Measurable Ω (ℝ≥0 → ℝ) mX inferInstance X :=
      measurable_iff_comap_le.mpr le_rfl
    have hxt := (measurable_pi_apply t).comp hx
    have hyt := (ContinuousMap.measurable_eval t).comp hmY
    intro A hA
    refine ⟨hyt hA, (fun ω => X ω t) ⁻¹' A, hxt hA, ?_⟩
    filter_upwards [he t] with ω hω
    simp only [Set.mem_preimage, hω]
  have haug := (@brownianNullAugmentedField_indep_right Ω mΩ P m₂ mX hi.symm).symm
  exact indep_of_indep_of_le_left haug hYm.comap_le

end ProSto.Basics
