import ProSto.Conditioning.SourceConditionalEssentialSupremumKernel
import ProSto.Conditioning.ConditionalKernelOriginalSpace

/-! Actual kernel essential suprema give measurable least conditional
envelopes on the original space. This is an internal disintegration
interface; the source construction subsequently derives its kernel and
joint identity from primitive original random variables. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceKernelEssentialSupremum_original_properties
    {Ω F E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace F] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (Y : Ω → F) (hX : Measurable X) (hY : Measurable Y)
    (K : Kernel F E) [IsMarkovKernel K]
    (hJoint : P.map (fun ω => (Y ω,X ω))=(P.map Y) ⊗ₘ K)
    (f : E → ℝ≥0∞) (hf : Measurable f) :
    Measurable[MeasurableSpace.comap Y inferInstance] (fun ω => sourceKernelEssentialSupremum K f (Y ω)) ∧
    (fun ω => f (X ω)) ≤ᵐ[P] (fun ω => sourceKernelEssentialSupremum K f (Y ω)) ∧
    ∀ G : F → ℝ≥0∞, Measurable G →
      (fun ω => f (X ω)) ≤ᵐ[P] (fun ω => G (Y ω)) →
      (fun ω => sourceKernelEssentialSupremum K f (Y ω)) ≤ᵐ[P] (fun ω => G (Y ω)) := by
  have hN := sourceKernelEssentialSupremum_measurable K f hf
  have hPair : Measurable (fun ω => (Y ω,X ω)) := hY.prodMk hX
  have hYm : Measurable[MeasurableSpace.comap Y inferInstance] Y :=
    measurable_iff_comap_le.mpr le_rfl
  refine ⟨hN.comp hYm,?_,?_⟩
  · have hEvent : MeasurableSet {p : F × E | f p.2 ≤ sourceKernelEssentialSupremum K f p.1} :=
      measurableSet_le (hf.comp measurable_snd) (hN.comp measurable_fst)
    have hprod : ∀ᵐ p ∂((P.map Y) ⊗ₘ K), f p.2 ≤ sourceKernelEssentialSupremum K f p.1 :=
      Measure.ae_compProd_of_ae_ae hEvent (Filter.Eventually.of_forall fun y => ae_le_essSup (μ := K y) (f := f))
    rw [← hJoint] at hprod
    exact ae_of_ae_map hPair.aemeasurable hprod
  · intro G hG hbound
    have hEvent : MeasurableSet {p : F × E | f p.2 ≤ G p.1} :=
      measurableSet_le (hf.comp measurable_snd) (hG.comp measurable_fst)
    have hp : ∀ᵐ p ∂P.map (fun ω => (Y ω,X ω)), f p.2 ≤ G p.1 :=
      (ae_map_iff hPair.aemeasurable hEvent).mpr hbound
    rw [hJoint] at hp
    have hFib := Measure.ae_ae_of_ae_compProd hp
    have hSup : ∀ᵐ y ∂P.map Y, sourceKernelEssentialSupremum K f y ≤ G y :=
      hFib.mono fun y hy => essSup_le_of_ae_le (G y) hy
    exact ae_of_ae_map hY.aemeasurable hSup

end ProSto.Conditioning
