import ProSto.Conditioning.SourceConvexArchiveNormalizationCanonical

/-! Direct positive-expectation interpretation when phi is nonnegative.
These formulas have no convex-moment restriction and identify the canonical
objects with the usual extended Jensen differences, without a support term. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexArchive_nonnegative_dispersion_interpretation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hi : Integrable X P) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ)
    (hp : ∀ x,0 ≤ φ x) :
    sourceConvexArchiveExtendedDispersion P X φ hφ=
      (∫⁻ ω,ENNReal.ofReal (φ (X ω)) ∂P)-ENNReal.ofReal (φ (∫ ω,X ω ∂P)) := by
  have h := sourceConvexArchive_affine_dispersion_eq_canonical P X hi φ hφ 0 0
    (fun x => by simpa only [zero_mul,zero_add] using hp x)
  have he : (fun ω => ENNReal.ofReal (sourceConvexArchiveAffineRemainder φ 0 0 (X ω)))=
      fun ω => ENNReal.ofReal (φ (X ω)) := by
    funext ω
    unfold sourceConvexArchiveAffineRemainder
    rw [zero_mul,zero_add,sub_zero]
  calc
    _ = sourceConvexArchiveAffineDispersion P X φ 0 0 := h.symm
    _ = _ := by
      unfold sourceConvexArchiveAffineDispersion
      rw [he]
      unfold sourceConvexArchiveAffineRemainder
      rw [zero_mul,zero_add,sub_zero]

theorem sourceConvexArchive_nonnegative_gap_interpretation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (X : Ω → ℝ) (hi : Integrable X P)
    (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) (hp : ∀ x,0 ≤ φ x) :
    letI : MeasurableSpace Ω := mΩ
    sourceConvexArchiveExtendedConditionalGap P B hB X hi φ hφ =ᵐ[P]
      fun ω => sourcePositiveConditionalAECandidate P B hB (fun ω => ENNReal.ofReal (φ (X ω)))
        (ENNReal.measurable_ofReal.comp_aemeasurable
          ((continuousOn_univ.mp (hφ.continuousOn isOpen_univ)).measurable.comp_aemeasurable hi.aemeasurable)) ω-
        ENNReal.ofReal (φ (sourceSignedConditionalCandidate P B hB X hi ω)) := by
  letI : MeasurableSpace Ω := mΩ
  have h := sourceConvexArchive_affine_gap_eq_canonical P B hB X hi φ hφ 0 0
    (fun x => by simpa only [zero_mul,zero_add] using hp x)
  have he : (fun ω => ENNReal.ofReal (sourceConvexArchiveAffineRemainder φ 0 0 (X ω)))=
      fun ω => ENNReal.ofReal (φ (X ω)) := by
    funext ω
    unfold sourceConvexArchiveAffineRemainder
    rw [zero_mul,zero_add,sub_zero]
  have hm : AEMeasurable (fun ω => ENNReal.ofReal (φ (X ω))) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((continuousOn_univ.mp (hφ.continuousOn isOpen_univ)).measurable.comp_aemeasurable hi.aemeasurable)
  have hc := sourcePositiveAECandidate_congr_ae P B hB _ _
    (sourceConvexNormalization_input_aemeasurable P X hi φ hφ 0 0) hm
    (Eventually.of_forall fun ω => congrFun he ω)
  filter_upwards [h,hc] with ω hω hc
  calc
    _ = sourceConvexArchiveAffineConditionalGap P B hB X hi φ hφ 0 0 ω := hω.symm
    _ = _ := by
      unfold sourceConvexArchiveAffineConditionalGap
      rw [hc]
      unfold sourceConvexArchiveAffineRemainder
      rw [zero_mul,zero_add,sub_zero]

end ProSto.Conditioning
