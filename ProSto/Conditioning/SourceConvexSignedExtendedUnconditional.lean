import ProSto.Conditioning.SourceConvexSignedExtendedConditional

/-! Standalone signed extended expectation and canonical dispersion identity
on the full original L1 domain, including infinite positive moments. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceSignedExtendedExpectation_of_integrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (hi : Integrable Y P) :
    sourceSignedExtendedExpectation P Y=(((∫ ω,Y ω ∂P) : ℝ) : EReal) := by
  have hp : 0≤∫ ω,max (Y ω) 0 ∂P := integral_nonneg (fun ω => le_max_right _ _)
  have he : (fun ω => max (Y ω) 0-max (-Y ω) 0)=Y := by
    funext ω
    exact max_zero_sub_max_neg_zero_eq_self (Y ω)
  have hh : (∫ ω,max (Y ω) 0 ∂P)-(∫ ω,max (-Y ω) 0 ∂P)=∫ ω,Y ω ∂P := by
    calc
      _ = ∫ ω,(max (Y ω) 0-max (-Y ω) 0) ∂P := (integral_sub hi.pos_part hi.neg.pos_part).symm
      _ = _ := congrArg (fun f : Ω → ℝ => ∫ ω,f ω ∂P) he
  unfold sourceSignedExtendedExpectation
  rw [←ofReal_integral_eq_lintegral_ofReal hi.pos_part (Eventually.of_forall fun _ => le_max_right _ _)]
  change (ENNReal.ofReal (∫ ω,max (Y ω) 0 ∂P) : EReal)-_= _
  rw [EReal.coe_ennreal_ofReal,max_eq_left hp,←EReal.coe_sub,hh]

theorem sourceSignedExtendedExpectation_of_nonintegrable
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (hy : AEMeasurable Y P) (hn : Integrable (fun ω => max (-Y ω) 0) P)
    (hi : ¬Integrable Y P) : sourceSignedExtendedExpectation P Y=⊤ := by
  have ht : (∫⁻ ω,ENNReal.ofReal (max (Y ω) 0) ∂P)=∞ := by
    by_contra ht
    have hp := (lintegral_ofReal_ne_top_iff_integrable
      (hy.max aemeasurable_const).aestronglyMeasurable
      (Eventually.of_forall fun _ => le_max_right _ _)).mp ht
    have he : (fun ω => max (Y ω) 0-max (-Y ω) 0)=Y := by
      funext ω
      exact max_zero_sub_max_neg_zero_eq_self (Y ω)
    exact hi (he ▸ hp.sub hn)
  unfold sourceSignedExtendedExpectation
  rw [ht]
  simp

theorem sourceConvexSignedExtended_dispersion
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hi : Integrable X P) (φ : ℝ → ℝ) (hφ : ConvexOn ℝ univ φ) :
    (sourceConvexArchiveExtendedDispersion P X φ hφ).toEReal=
      sourceSignedExtendedExpectation P (fun ω => φ (X ω))-
        (φ (∫ ω,X ω ∂P) : EReal) := by
  by_cases hf : Integrable (fun ω => φ (X ω)) P
  · rw [sourceConvexExtended_finite_dispersion P X hi φ hφ hf,
      sourceSignedExtendedExpectation_of_integrable P _ hf]
    change (ENNReal.ofReal (sourceConvexArchiveDispersion P X φ) : EReal)=_
    rw [EReal.coe_ennreal_ofReal,max_eq_left (sourceConvexArchive_dispersion_nonnegative P X φ hφ hi hf),←EReal.coe_sub]
    rfl
  · rw [sourceConvexExtended_infinite_dispersion P X hi φ hφ hf,
      sourceSignedExtendedExpectation_of_nonintegrable P _
        (sourceConvexSignedExtended_image_aemeasurable P X hi φ hφ)
        (sourceConvexExtended_negative_part_integrable P X hi φ hφ) hf]
    simp

end ProSto.Conditioning
