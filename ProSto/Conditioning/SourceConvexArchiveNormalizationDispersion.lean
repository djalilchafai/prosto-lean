import ProSto.Conditioning.SourceConvexArchiveNormalizationObjects

/-! The actual extended dispersion for an arbitrary valid affine minorant:
finite-domain identification and infinite-domain behavior. Only X is L1. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexNormalization_dispersion_finite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hi : Integrable X P) (φ : ℝ → ℝ) (a b : ℝ)
    (hl : ∀ x, a*x+b ≤ φ x) (hφX : Integrable (fun ω => φ (X ω)) P) :
    sourceConvexArchiveAffineDispersion P X φ a b=ENNReal.ofReal (sourceConvexArchiveDispersion P X φ) := by
  have ha : Integrable (fun ω => a*X ω+b) P := (hi.const_mul a).add (integrable_const b)
  have hr : Integrable (fun ω => sourceConvexArchiveAffineRemainder φ a b (X ω)) P := hφX.sub ha
  unfold sourceConvexArchiveAffineDispersion
  rw [←ofReal_integral_eq_lintegral_ofReal hr
    (Eventually.of_forall fun ω => sourceConvexNormalization_nonnegative φ a b hl (X ω)),
    ←ENNReal.ofReal_sub _ (sourceConvexNormalization_nonnegative φ a b hl _)]
  congr 1
  unfold sourceConvexArchiveAffineRemainder sourceConvexArchiveDispersion
  rw [integral_sub hφX ha]
  have he := integral_add (hi.const_mul a) (integrable_const b : Integrable (fun _ : Ω => b) P)
  change (∫ ω,a*X ω+b ∂P)=_ at he
  rw [he,integral_const_mul,integral_const]
  simp only [probReal_univ,one_smul]
  ring

theorem sourceConvexNormalization_dispersion_infinite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hi : Integrable X P) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ)
    (a b : ℝ) (hl : ∀ x, a*x+b ≤ φ x)
    (hInfinite : ¬Integrable (fun ω => φ (X ω)) P) :
    sourceConvexArchiveAffineDispersion P X φ a b=∞ := by
  have hm : AEStronglyMeasurable (fun ω => sourceConvexArchiveAffineRemainder φ a b (X ω)) P :=
    (sourceConvexNormalization_continuous φ hφ a b).comp_aestronglyMeasurable hi.aestronglyMeasurable
  have ht : (∫⁻ ω,ENNReal.ofReal (sourceConvexArchiveAffineRemainder φ a b (X ω)) ∂P)=∞ := by
    by_contra hn
    have hr := (lintegral_ofReal_ne_top_iff_integrable hm
      (Eventually.of_forall fun ω => sourceConvexNormalization_nonnegative φ a b hl (X ω))).mp hn
    have ha : Integrable (fun ω => a*X ω+b) P := (hi.const_mul a).add (integrable_const b)
    have he : (fun ω => sourceConvexArchiveAffineRemainder φ a b (X ω)+(a*X ω+b))=
        fun ω => φ (X ω) := by
      funext ω
      exact sub_add_cancel _ _
    exact hInfinite (he ▸ hr.add ha)
  unfold sourceConvexArchiveAffineDispersion
  rw [ht,ENNReal.top_sub ENNReal.ofReal_ne_top]

theorem sourceConvexArchive_affine_dispersion_eq_canonical
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hi : Integrable X P) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ)
    (a b : ℝ) (hl : ∀ x, a*x+b ≤ φ x) :
    sourceConvexArchiveAffineDispersion P X φ a b=sourceConvexArchiveExtendedDispersion P X φ hφ := by
  by_cases h : Integrable (fun ω => φ (X ω)) P
  · rw [sourceConvexNormalization_dispersion_finite P X hi φ a b hl h,
      sourceConvexExtended_finite_dispersion P X hi φ hφ h]
  · rw [sourceConvexNormalization_dispersion_infinite P X hi φ hφ a b hl h,
      sourceConvexExtended_infinite_dispersion P X hi φ hφ h]

end ProSto.Conditioning
