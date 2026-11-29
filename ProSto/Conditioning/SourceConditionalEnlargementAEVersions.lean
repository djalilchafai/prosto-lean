import ProSto.Conditioning.SourceConditionalEnlargementPositive
import ProSto.Conditioning.SourceConditionalEnlargementConditionalIndependence

/-! Original-space AE input classes for source419–421/603–622.
Independence of C and sigma(X) sup B is derived to be stable under actual
AE equality, using the actual joint observation (X,id_B). A raw measurable
positive version is then constructed; no version or independence contract
for that version is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourceEnlargement_indep_join_congr
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    (P : Measure Ω) (B C : MeasurableSpace Ω) (X Y : Ω → E) (he : X =ᵐ[P] Y)
    (hIndep : Indep C (MeasurableSpace.comap X inferInstance ⊔ B) P) :
    Indep C (MeasurableSpace.comap Y inferInstance ⊔ B) P := by
  letI : MeasurableSpace Ω := mΩ
  have hp : @IndepFun Ω Ω (E × Ω) mΩ C (mE.prod B) id (fun ω => (X ω,ω)) P := by
    change Indep (MeasurableSpace.comap id C) ((mE.prod B).comap (fun ω => (X ω,ω))) P
    simpa only [MeasurableSpace.comap_prodMk,show (fun ω : Ω => ω)=id from rfl,MeasurableSpace.comap_id] using hIndep
  have hxy : (fun ω => (X ω,ω)) =ᵐ[P] fun ω => (Y ω,ω) :=
    he.mono fun ω h => Prod.ext h rfl
  have hpY := hp.congr (EventuallyEq.rfl : id =ᵐ[P] id) hxy
  change Indep (MeasurableSpace.comap id C) ((mE.prod B).comap (fun ω => (Y ω,ω))) P at hpY
  simpa only [MeasurableSpace.comap_prodMk,show (fun ω : Ω => ω)=id from rfl,MeasurableSpace.comap_id] using hpY

 theorem sourcePositiveCandidate_enlargement_ae_source
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B C : MeasurableSpace Ω) (hB : B ≤ mΩ) (hC : C ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : AEMeasurable[mΩ] X P)
    (hIndep : Indep C (MeasurableSpace.comap X inferInstance ⊔ B) P) :
    letI : MeasurableSpace Ω := mΩ
    ∃ (Y : Ω → ℝ≥0∞) (hY : Measurable[mΩ] Y), Y =ᵐ[P] X ∧
      (sourcePositiveConditionalCandidate P (B ⊔ C) (sup_le hB hC) Y hY =ᵐ[P]
        sourcePositiveConditionalCandidate P B hB Y hY) ∧
      SourceConditionalIndependentOfSigma (mΩ:=mΩ) P B hB C hC X hX := by
  letI : MeasurableSpace Ω := mΩ
  have hy := hX.measurable_mk
  have he := hX.ae_eq_mk
  have hind := sourceEnlargement_indep_join_congr P B C X (hX.mk X) he hIndep
  exact ⟨hX.mk X,hy,he.symm,sourcePositiveCandidate_enlargement P B C hB hC _ hy hind,
    sourceConditionalIndependentOfSigma_of_indep_join P B C hB hC X hX hIndep⟩

 theorem sourcePositiveRealCandidate_enlargement_ae_source
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B C : MeasurableSpace Ω) (hB : B ≤ mΩ) (hC : C ≤ mΩ)
    (X : Ω → ℝ) (hX : AEMeasurable[mΩ] X P) (hpos : 0 ≤ᵐ[P] X)
    (hIndep : Indep C (MeasurableSpace.comap X inferInstance ⊔ B) P) :
    letI : MeasurableSpace Ω := mΩ
    ∃ (Y : Ω → ℝ≥0∞) (hY : Measurable[mΩ] Y),
      (∀ᵐ ω ∂P, Y ω=ENNReal.ofReal (X ω) ∧ (Y ω).toReal=X ω) ∧
      (sourcePositiveConditionalCandidate P (B ⊔ C) (sup_le hB hC) Y hY =ᵐ[P]
        sourcePositiveConditionalCandidate P B hB Y hY) ∧
      SourceConditionalIndependentOfSigma (mΩ:=mΩ) P B hB C hC X hX := by
  letI : MeasurableSpace Ω := mΩ
  have hmBase : Measurable[MeasurableSpace.comap X inferInstance] X := Measurable.of_comap_le le_rfl
  have hmOf : Measurable[MeasurableSpace.comap X inferInstance] (fun ω => ENNReal.ofReal (X ω)) :=
    ENNReal.measurable_ofReal.comp hmBase
  have hind := indep_of_indep_of_le_right hIndep
    (sup_le (hmOf.comap_le.trans le_sup_left) le_sup_right)
  have hOf : AEMeasurable (fun ω => ENNReal.ofReal (X ω)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hX
  obtain ⟨Y,hY,he,hce,hfoot⟩ := sourcePositiveCandidate_enlargement_ae_source P B C hB hC _ hOf hind
  refine ⟨Y,hY,?_,hce,sourceConditionalIndependentOfSigma_of_indep_join P B C hB hC X hX hIndep⟩
  filter_upwards [he,hpos] with ω he hn
  exact ⟨he,by rw [he,ENNReal.toReal_ofReal hn]⟩

end ProSto.Conditioning
