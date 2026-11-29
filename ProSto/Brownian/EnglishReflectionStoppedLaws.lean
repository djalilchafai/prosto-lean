import ProSto.Brownian.EnglishReflectionPrinciple

/-! First-hit strong Markov laws of the original Brownian observations,
including spaces whose ambient sigma algebra is incomplete. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

private theorem completed_stopped_future {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (a : ℝ) :
    let T := brownianLevelHittingTime B a
    let Y := scalarBrownianStoppedShift B T
    IndepFun T Y P ∧ P.map Y = P.map (fun ω t => B t ω) := by
  let T := brownianLevelHittingTime B a
  let F := brownianNullAugmentedFiltration P (scalarBrownianNaturalFiltration B hm)
  have hBadapt (r : ℝ≥0) : Measurable[F r] (B r) :=
    (bmprop_natural_adapted B hm r).mono (brownianNullAugmentedFiltration_base_le P _ r) le_rfl
  have hT : IsStoppingTime F T := brownianLevelHittingTime_isStoppingTime P F
    (brownianNullAugmentedFiltration_complete P _) B hBadapt hB.cont a
  let V : ℝ≥0 → Ω → Fin 1 → ℝ := fun r ω _ => B r ω
  let S := sourceBrownianStoppedShift V T
  let e : (ℝ≥0 → Fin 1 → ℝ) → ℝ≥0 → ℝ := fun p r => p r 0
  have he : Measurable e := Measurable.of_eval (fun r => (measurable_pi_apply 0).comp (measurable_pi_apply r))
  have hmV : Measurable (fun ω r => V r ω) := Measurable.of_eval (fun r => Measurable.of_eval (fun _ => hm r))
  have hf : ∀ᵐ ω ∂P, T ω < ∞ := (brownianLevelHittingTime_finite_ae hB hm).mono (fun _ h => (h a).1)
  have hE : {ω | T ω < ∞} =ᵐ[P] univ := hf.mono (fun _ h => propext ⟨fun _ => trivial,fun _ => h⟩)
  have hp : P {ω | T ω < ∞} = 1 := by rw [measure_congr hE, measure_univ]
  have hc : cond P {ω | T ω < ∞} = P := by
    rw [ProbabilityTheory.cond,hp,inv_one,one_smul,Measure.restrict_congr_set hE,Measure.restrict_univ]
  have hs := bm_strong_markov_ae_companion 1 P F V
    (scalarBrownian_finOne_completed_filtered hB hm) T hT (by rw [hp]; exact zero_lt_one)
  rw [hc] at hs
  have hS : AEMeasurable S P := hs.2.2.2.1.aemeasurable
  have hi : IndepFun S T P := (IndepFun_iff_Indep _ _ _).mpr
    (indep_of_indep_of_le_right hs.2.2.2.2.1 (brownian_stopping_time_measurable_in_source_sigma F T hT).comap_le)
  refine ⟨(hi.comp he measurable_id).symm, ?_⟩
  have h := congrArg (fun μ => Measure.map e μ) hs.2.2.2.1.map_eq
  rw [AEMeasurable.map_map_of_aemeasurable he.aemeasurable hS,Measure.map_map he hmV] at h
  exact h

/-- The actual post-hit increment path is independent of the hit, has the
original path law, is invariant under negation, and is symmetric jointly with
the hit. All four statements are on the original sample space. -/
theorem english_reflection_original_stopped_laws {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (a : ℝ) :
    let T := brownianLevelHittingTime B a
    let Y := scalarBrownianStoppedShift B T
    AEMeasurable Y P ∧ IndepFun T Y P ∧ P.map Y = P.map (fun ω t => B t ω) ∧
      P.map Y = P.map (fun ω r => -Y ω r) ∧
      P.map (fun ω => (T ω,Y ω)) = P.map (fun ω => (T ω,fun r => -Y ω r)) := by
  let T := brownianLevelHittingTime B a
  let Y := scalarBrownianStoppedShift B T
  have hT : AEMeasurable T P := source_levelHit_aemeasurable P B hm hB.cont a
  have hY : AEMeasurable Y P := by
    let V : ℝ≥0 → Ω → Fin 1 → ℝ := fun r ω _ => B r ω
    let S := hT.mk T
    have hmV (r : ℝ≥0) : Measurable (V r) := Measurable.of_eval fun _ => hm r
    have hcV : ∀ᵐ ω ∂P, Continuous (fun r => V r ω) := hB.cont.mono fun _ h => continuous_pi fun _ => h
    have he : Measurable (fun p : ℝ≥0 → Fin 1 → ℝ => fun r => p r 0) := Measurable.of_eval
      (fun r => (measurable_pi_apply 0).comp (measurable_pi_apply r))
    apply (he.comp_aemeasurable (sourceBrownianStoppedShift_aemeasurable P V hmV hcV S hT.measurable_mk)).congr
    filter_upwards [hT.ae_eq_mk] with ω hω
    funext r
    simp [Y, scalarBrownianStoppedShift, sourceBrownianStoppedShift, sourceBrownianStoppedFuture,
      sourceBrownianStoppedValue, S, V, hω]
  let := brownian_completion_isProbability P
  have hQ := completed_stopped_future P.completion B (brownian_completion_isBrownian P hB)
    (brownian_completion_eval_measurable P B hm) a
  have hi : IndepFun T Y P := by
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro s u hs hu
    exact hQ.1.measure_inter_preimage_eq_mul s u hs hu
  have hmap : P.map Y = P.map (fun ω t => B t ω) := by
    have hmB : Measurable (fun ω t => B t ω) := Measurable.of_eval hm
    have hYQ : AEMeasurable (fun ω : NullMeasurableSpace Ω P => Y ω) P.completion :=
      hY.comp_quasiMeasurePreserving (brownian_completion_identity_measurePreserving P).quasiMeasurePreserving
    ext D hD
    have h := congrArg (fun μ : Measure (ℝ≥0 → ℝ) => μ D) hQ.2
    change (P.completion.map (fun ω : NullMeasurableSpace Ω P => Y ω)) D = (P.completion.map (fun (ω : NullMeasurableSpace Ω P) t => B t ω)) D at h
    rw [Measure.map_apply_of_aemeasurable hYQ hD,Measure.map_apply
      (Measurable.of_eval (brownian_completion_eval_measurable P B hm)) hD] at h
    rw [Measure.map_apply_of_aemeasurable hY hD,Measure.map_apply hmB hD]
    exact h
  have hmB : Measurable (fun ω t => B t ω) := Measurable.of_eval hm
  have hneg : Measurable (fun p : ℝ≥0 → ℝ => fun r => -p r) := Measurable.of_eval (fun r => (measurable_pi_apply r).neg)
  have hn : AEMeasurable (fun ω r => -Y ω r) P := hneg.comp_aemeasurable hY
  have hsym : P.map Y = P.map (fun ω r => -Y ω r) := by
    calc
      P.map Y = P.map (fun ω r => B r ω) := hmap
      _ = P.map (fun ω r => -B r ω) := brownian_pathMap_law_eq hB hB.neg hm (fun r => (hm r).neg)
      _ = (P.map (fun ω r => B r ω)).map (fun p r => -p r) := (Measure.map_map hneg hmB).symm
      _ = (P.map Y).map (fun p r => -p r) := by rw [hmap]
      _ = P.map (fun ω r => -Y ω r) := AEMeasurable.map_map_of_aemeasurable hneg.aemeasurable hY
  have hi' : IndepFun T (fun ω r => -Y ω r) P := hi.comp measurable_id hneg
  exact ⟨hY,hi,hmap,hsym,(IndepFun.map_prod_eq_prod_map_map hT hY hi).trans
    ((congrArg (fun μ => (P.map T).prod μ) hsym).trans (IndepFun.map_prod_eq_prod_map_map hT hn hi').symm)⟩

/-- The uncentered post-hit path starts at a, is independent of the hit,
has the law of the translated original Brownian path, and is invariant in law
under pointwise reflection around a. -/
theorem english_reflection_actual_posthit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) (a : ℝ) :
    let T := brownianLevelHittingTime B a
    let U := fun ω r => B ((T ω).toNNReal+r) ω
    (∀ᵐ ω ∂P, U ω 0 = a ∧ ∀ r, U ω r = a + scalarBrownianStoppedShift B T ω r) ∧
    IndepFun T U P ∧
    P.map U = P.map (fun ω r => a+B r ω) ∧ P.map U = P.map (fun ω r => 2*a-U ω r) := by
  let T := brownianLevelHittingTime B a
  let U := fun ω r => B ((T ω).toNNReal+r) ω
  let Y := scalarBrownianStoppedShift B T
  let A := fun p : ℝ≥0 → ℝ => fun r => a+p r
  let N := fun p : ℝ≥0 → ℝ => fun r => -p r
  have hA : Measurable A := Measurable.of_eval (fun r => measurable_const.add (measurable_pi_apply r))
  have hN : Measurable N := Measurable.of_eval (fun r => (measurable_pi_apply r).neg)
  obtain ⟨hmY,hI,hL,hS,_⟩ := english_reflection_original_stopped_laws P B hB hm a
  have hU : ∀ᵐ ω ∂P, U ω 0 = a ∧ ∀ r, U ω r = a+Y ω r := by
    filter_upwards [brownianLevelHittingTime_finite_ae hB hm] with ω hω
    obtain ⟨hfin,hlev⟩ := hω a
    change T ω < ∞ at hfin
    change B (T ω).toNNReal ω = a at hlev
    refine ⟨by simpa [U] using hlev,fun r => ?_⟩
    simp [U,Y,scalarBrownianStoppedShift,sourceBrownianStoppedShift,sourceBrownianStoppedValue,
      sourceBrownianStoppedFuture,hfin.ne,hlev]
  have he : U =ᵐ[P] A ∘ Y := hU.mono (fun _ h => funext h.2)
  have he' : (fun ω r => 2*a-U ω r) =ᵐ[P] A ∘ N ∘ Y :=
    hU.mono (fun ω h => funext (fun r => by change 2*a-U ω r = a+ -Y ω r; rw [h.2 r]; ring))
  have hBM : Measurable (fun ω r => B r ω) := Measurable.of_eval hm
  have hy : P.map U = (P.map Y).map A := (Measure.map_congr he).trans
    (AEMeasurable.map_map_of_aemeasurable hA.aemeasurable hmY).symm
  refine ⟨hU,(hI.comp measurable_id hA).congr .rfl he.symm,?_,?_⟩
  · exact hy.trans ((congrArg (Measure.map A) hL).trans (Measure.map_map hA hBM))
  · have hn : AEMeasurable (N ∘ Y) P := hN.comp_aemeasurable hmY
    exact hy.trans ((congrArg (Measure.map A) hS).trans
      ((AEMeasurable.map_map_of_aemeasurable hA.aemeasurable hn).trans (Measure.map_congr he'.symm)))

end ProSto.Brownian

