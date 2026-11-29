import ProSto.Conditioning.SourceConditionalNoiseFunctionalIntegrableRows
import ProSto.Conditioning.SourceSignedConditionalNormBounds

/-! The full signed L1 continuation of the archived functional route. Row
integrability is derived almost everywhere at the observed parameter; it is
not imposed for every unused parameter. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceNoiseFunctional_signed_row
    {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) (X : Ω → E) (hX : Measurable X) (f : E × F → ℝ)
    (hf : Measurable f) (y : F)
    (hp : sourceConditionalNoisePositiveAverage P X (fun p => ENNReal.ofReal (max (f p) 0)) y < ∞)
    (hn : sourceConditionalNoisePositiveAverage P X (fun p => ENNReal.ofReal (max (-f p) 0)) y < ∞) :
    Integrable (fun ω => f (X ω,y)) P ∧
      sourceConditionalNoiseSignedAverage P X f y =
        (sourceConditionalNoisePositiveAverage P X (fun p => ENNReal.ofReal (max (f p) 0)) y).toReal -
        (sourceConditionalNoisePositiveAverage P X (fun p => ENNReal.ofReal (max (-f p) 0)) y).toReal := by
  have hmp : Measurable (fun p => max (f p) 0) := hf.max measurable_const
  have hmn : Measurable (fun p => max (-f p) 0) := hf.neg.max measurable_const
  have hip := sourceNoiseFunctional_nonnegative_row_integrable P X hX _ hmp
    (fun _ => le_max_right _ _) y hp
  have hin := sourceNoiseFunctional_nonnegative_row_integrable P X hX _ hmn
    (fun _ => le_max_right _ _) y hn
  have heq : (fun ω => max (f (X ω,y)) 0 - max (-f (X ω,y)) 0) = fun ω => f (X ω,y) := by
    funext ω
    exact max_zero_sub_max_neg_zero_eq_self _
  refine ⟨heq ▸ hip.sub hin, ?_⟩
  have hv : sourceConditionalNoiseSignedAverage P X f y =
      sourceConditionalNoiseSignedAverage P X (fun p => max (f p) 0) y -
      sourceConditionalNoiseSignedAverage P X (fun p => max (-f p) 0) y := by
    change (∫ ω, f (X ω,y) ∂P) = _
    rw [←heq, integral_sub hip hin]
    rfl
  rw [hv, sourceNoiseFunctional_nonnegative_row_integral P X hX _ hmp
    (fun _ => le_max_right _ _) y hp,
    sourceNoiseFunctional_nonnegative_row_integral P X hX _ hmn
      (fun _ => le_max_right _ _) y hn]

theorem sourceNoiseFunctional_signed_source
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ) (hf : Measurable f)
    (hi : Integrable (fun ω => f (X ω,Y ω)) P) :
    letI : MeasurableSpace Ω := mΩ
    (∀ᵐ ω ∂P, Integrable (fun a => f (X a,Y ω)) P) ∧
    Integrable (fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)) P ∧
    (sourceSignedConditionalCandidate P B hB (fun ω => f (X ω,Y ω)) hi =ᵐ[P]
      fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)) := by
  letI : MeasurableSpace Ω := mΩ
  have hip : Integrable (fun ω => max (f (X ω,Y ω)) 0) P := hi.pos_part
  have hin : Integrable (fun ω => max (-f (X ω,Y ω)) 0) P := hi.neg.pos_part
  obtain ⟨hfp,hep⟩ := sourceNoiseFunctional_positive_row_finite P B hB X Y hX hY hIndep
    (fun p => max (f p) 0) (hf.max measurable_const) (fun _ => le_max_right _ _) hip
  obtain ⟨hfn,hen⟩ := sourceNoiseFunctional_positive_row_finite P B hB X Y hX hY hIndep
    (fun p => max (-f p) 0) (hf.neg.max measurable_const) (fun _ => le_max_right _ _) hin
  have heq : (fun ω => max (f (X ω,Y ω)) 0 - max (-f (X ω,Y ω)) 0) = fun ω => f (X ω,Y ω) := by
    funext ω
    exact max_zero_sub_max_neg_zero_eq_self _
  have hc := sourceSignedCandidate_sub P B hB _ _ hip hin
  have hid := sourceSignedCandidate_congr_ae P B hB _ _ hi (hip.sub hin)
    (Eventually.of_forall fun ω => (congrFun heq ω).symm)
  have hout : sourceSignedConditionalCandidate P B hB (fun ω => f (X ω,Y ω)) hi =ᵐ[P]
      fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω) := by
    filter_upwards [hfp,hfn,hep,hen,hc,hid] with ω hfp hfn hep hen hc hid
    have hr := (sourceNoiseFunctional_signed_row P X hX f hf (Y ω) hfp hfn).2
    calc
      _ = _ := hid
      _ = _ := hc
      _ = _ := by rw [hr,hep,hen]
  refine ⟨?_, (sourceSignedCandidate_properties P B hB _ hi).2.1.congr hout, hout⟩
  filter_upwards [hfp,hfn] with ω hfp hfn
  exact (sourceNoiseFunctional_signed_row P X hX f hf (Y ω) hfp hfn).1

end ProSto.Conditioning
