import ProSto.Conditioning.SourceConvexArchiveNormalizationSignedParts

/-! Extended conditional balance for nonnegative real inputs whose actual
difference is integrable. Infinite conditional moments are allowed; only
finite conditional positive/negative parts of the shift are added. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

theorem sourceConvexNormalization_conditional_balance
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (hB : B ≤ mΩ) (u v : Ω → ℝ)
    (hu : AEMeasurable u P) (hv : AEMeasurable v P)
    (hpu : 0 ≤ᵐ[P] u) (hpv : 0 ≤ᵐ[P] v)
    (hi : Integrable (fun ω => u ω-v ω) P) :
    letI : MeasurableSpace Ω := mΩ
    let cp := sourceSignedConditionalCandidate P B hB (fun ω => max (u ω-v ω) 0) hi.pos_part
    let cn := sourceSignedConditionalCandidate P B hB (fun ω => max (-(u ω-v ω)) 0) hi.neg.pos_part
    ∀ᵐ ω ∂P, 0 ≤ cp ω ∧ 0 ≤ cn ω ∧
      sourceSignedConditionalCandidate P B hB (fun ω => u ω-v ω) hi ω=cp ω-cn ω ∧
      sourcePositiveConditionalAECandidate P B hB (fun ω => ENNReal.ofReal (u ω))
        (ENNReal.measurable_ofReal.comp_aemeasurable hu) ω+ENNReal.ofReal (cn ω)=
      sourcePositiveConditionalAECandidate P B hB (fun ω => ENNReal.ofReal (v ω))
        (ENNReal.measurable_ofReal.comp_aemeasurable hv) ω+ENNReal.ofReal (cp ω) := by
  letI : MeasurableSpace Ω := mΩ
  dsimp only
  let dp := fun ω => max (u ω-v ω) 0
  let dn := fun ω => max (-(u ω-v ω)) 0
  have hp : 0 ≤ᵐ[P] dp := Eventually.of_forall fun _ => le_max_right _ _
  have hn : 0 ≤ᵐ[P] dn := Eventually.of_forall fun _ => le_max_right _ _
  have hou := ENNReal.measurable_ofReal.comp_aemeasurable hu
  have hov := ENNReal.measurable_ofReal.comp_aemeasurable hv
  have hop := ENNReal.measurable_ofReal.comp_aemeasurable hi.pos_part.aemeasurable
  have hon := ENNReal.measurable_ofReal.comp_aemeasurable hi.neg.pos_part.aemeasurable
  have he : (fun ω => ENNReal.ofReal (u ω)+ENNReal.ofReal (dn ω)) =ᵐ[P]
      fun ω => ENNReal.ofReal (v ω)+ENNReal.ofReal (dp ω) := by
    filter_upwards [hpu,hpv] with ω hu hv
    rw [←ENNReal.ofReal_add hu (le_max_right _ _),←ENNReal.ofReal_add hv (le_max_right _ _)]
    congr 1
    have hh := max_zero_sub_max_neg_zero_eq_self (u ω-v ω)
    change u ω+max (-(u ω-v ω)) 0=v ω+max (u ω-v ω) 0
    linarith
  have hc := sourcePositiveAECandidate_congr_ae P B hB _ _ (hou.add hon) (hov.add hop) he
  have ha := sourceConvexNormalization_positive_add P B hB _ _ hou hon
  have hb := sourceConvexNormalization_positive_add P B hB _ _ hov hop
  have hcp := sourceConvexNormalization_integrable_positive P B hB dp hi.pos_part hp
  have hcn := sourceConvexNormalization_integrable_positive P B hB dn hi.neg.pos_part hn
  obtain ⟨hnp,hnn,hparts⟩ := sourceConvexNormalization_signed_parts P B hB (fun ω => u ω-v ω) hi
  filter_upwards [hc,ha,hb,hcp,hcn,hnp,hnn,hparts] with ω hc ha hb hcp hcn hnp hnn hparts
  refine ⟨hnp,hnn,hparts,?_⟩
  calc
    _ = _ := congrArg (fun z => sourcePositiveConditionalAECandidate P B hB
      (fun ω => ENNReal.ofReal (u ω)) hou ω+z) hcn.symm
    _ = _ := ha.symm
    _ = _ := hc
    _ = _ := hb
    _ = _ := congrArg (fun z => sourcePositiveConditionalAECandidate P B hB
      (fun ω => ENNReal.ofReal (v ω)) hov ω+z) hcp

end ProSto.Conditioning
