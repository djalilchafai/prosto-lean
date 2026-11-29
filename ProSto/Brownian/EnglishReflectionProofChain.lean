import ProSto.Brownian.EnglishReflectionStoppedLaws
import ProSto.Brownian.EnglishD14D15D16SourceResolution

/-! English proof of reflection, with all joint probabilities evaluated on
the original Brownian space and explicit zero-time partition conditions. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- The source convention for almost-sure inclusion of two arbitrary events. -/
theorem english_ae_inclusion_good_event {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A B : Set Ω) :
    (∀ᵐ ω ∂P, ω ∈ A → ω ∈ B) ↔
      ∃ G : Set Ω, MeasurableSet G ∧ P G = 1 ∧ A ∩ G ⊆ B ∩ G := by
  constructor
  · intro h
    obtain ⟨G,hG,hm,hAB⟩ := h.exists_measurable_mem
    have hfull : G =ᵐ[P] univ := (show ∀ᵐ ω ∂P, ω ∈ G from hG).mono (fun ω hω => propext ⟨fun _ => trivial, fun _ => hω⟩)
    exact ⟨G,hm,(measure_congr hfull).trans measure_univ,fun ω hω => ⟨hAB ω hω.2 hω.1,hω.2⟩⟩
  · rintro ⟨G,hm,hp,hAB⟩
    have hG : ∀ᵐ ω ∂P, ω ∈ G := ae_iff.mpr (by
      change P Gᶜ = 0; rw [prob_compl_eq_one_sub hm,hp,tsub_self])
    exact hG.mono fun ω hω h => (hAB ⟨h,hω⟩).1

/-- The hit/supremum equivalence and each intermediate containment in the
source's reduction of item (i) to item (ii). -/
theorem english_reflection_event_geometry {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ a)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (brownianLevelHittingTime B a ω ≤ t ↔ a ≤ pathSupremum (B := B) t ω) ∧
      (2*a-b ≤ B t ω ↔ a-b ≤ B t ω-a) ∧
      (a-b ≤ B t ω-a → 0 ≤ B t ω-a) ∧
      (0 ≤ B t ω-a → a ≤ pathSupremum (B := B) t ω) ∧
      (2*a-b ≤ B t ω → brownianLevelHittingTime B a ω ≤ t) := by
  filter_upwards [hB.cont,hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc hz
  have h := brownian_hit_le_iff_sup_of_zero B a ha ω t hc hz
  have hsup := brownian_eval_le_pathSupremum B ω t hc
  exact ⟨h,⟨fun _ => by linarith, fun _ => by linarith⟩,fun _ => by linarith,
    fun _ => by linarith,fun _ => h.mpr (by linarith)⟩

/-- Geometric equivalence of the two reflection statements on the same
source observation, independently of the proof of either probability identity. -/
theorem english_reflection_items_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ a)
    (t : ℝ≥0) :
    (P {ω | brownianLevelHittingTime B a ω ≤ t ∧ B t ω-a ≤ -(a-b)} =
      P {ω | brownianLevelHittingTime B a ω ≤ t ∧ a-b ≤ B t ω-a}) ↔
    (P {ω | a ≤ pathSupremum (B := B) t ω ∧ B t ω ≤ b} = P {ω | 2*a-b ≤ B t ω}) := by
  have hgeom := english_reflection_event_geometry P B hB a b ha hb t
  have hL : {ω | brownianLevelHittingTime B a ω ≤ t ∧ B t ω-a ≤ -(a-b)} =ᵐ[P]
      {ω | a ≤ pathSupremum (B := B) t ω ∧ B t ω ≤ b} := by
    filter_upwards [hgeom] with ω hω
    exact propext (and_congr hω.1 (show B t ω-a ≤ -(a-b) ↔ B t ω ≤ b by
      constructor <;> intro h <;> linarith))
  have hR : {ω | brownianLevelHittingTime B a ω ≤ t ∧ a-b ≤ B t ω-a} =ᵐ[P]
      {ω | 2*a-b ≤ B t ω} := by
    filter_upwards [hgeom] with ω hω
    exact propext ⟨fun h => hω.2.1.mpr h.2,fun h => ⟨hω.2.2.2.2 h,hω.2.1.mp h⟩⟩
  rw [measure_congr hL,measure_congr hR]

/-- Joint sign symmetry of the actual first hit and post-hit path survives
evaluation at the random lag t−T. This proof chooses a measurable version of
T on the original space, so it also applies on incomplete spaces. -/
theorem english_hit_random_lag_symmetry {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (hm : ∀ r, Measurable (B r)) (a b : ℝ) (t : ℝ≥0) :
    let T := brownianLevelHittingTime B a
    let Y := scalarBrownianStoppedShift B T
    P {ω | T ω ≤ t ∧ Y ω (t-(T ω).toNNReal) ≤ b-a} =
      P {ω | T ω ≤ t ∧ -Y ω (t-(T ω).toNNReal) ≤ b-a} := by
  let T := brownianLevelHittingTime B a
  let Y := scalarBrownianStoppedShift B T
  obtain ⟨hY,_,_,_,hs⟩ := english_reflection_original_stopped_laws P B hB hm a
  have hT := source_levelHit_aemeasurable P B hm hB.cont a
  let S := hT.mk T
  have hTS : T =ᵐ[P] S := hT.ae_eq_mk
  have hj : P.map (fun ω => (S ω,Y ω)) = P.map (fun ω => (S ω,fun r => -Y ω r)) :=
    (Measure.map_congr (hTS.mono fun ω h => by change (S ω,Y ω)=(T ω,Y ω); rw [h])).trans
      (hs.trans (Measure.map_congr (hTS.mono fun ω h => by
        change (T ω,fun r => -Y ω r)=(S ω,fun r => -Y ω r); rw [h])))
  have hc : ∀ᵐ ω ∂P, Continuous (Y ω) := hB.cont.mono fun ω h =>
    (continuous_apply 0).comp (sourceBrownianStoppedShift_continuous (fun r ω (_ : Fin 1) => B r ω)
      T ω (continuous_pi fun _ => h))
  let u : ℝ≥0∞ → ℝ≥0 := fun z => t-z.toNNReal
  have hu : Measurable u := measurable_const.sub ENNReal.measurable_toNNReal
  have hn : AEMeasurable (fun ω r => -Y ω r) P :=
    (Measurable.of_eval fun r => (measurable_pi_apply r).neg).comp_aemeasurable hY
  have hX := brownian_random_path_evaluation_aemeasurable P S hT.measurable_mk Y hY hc u hu
  have hZ := brownian_random_path_evaluation_aemeasurable P S hT.measurable_mk _ hn
    (hc.mono fun _ h => h.neg) u hu
  have he := brownian_random_path_evaluation_symmetry P S hT.measurable_mk Y hY hc u hu hj
  let K : Set (ℝ≥0∞ × ℝ) := {p | p.1 ≤ t ∧ p.2 ≤ b-a}
  have hK : MeasurableSet K := (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd measurable_const)
  have h := congrArg (fun ν : Measure (ℝ≥0∞ × ℝ) => ν K) he
  rw [Measure.map_apply_of_aemeasurable hX hK, Measure.map_apply_of_aemeasurable hZ hK] at h
  change P {ω | S ω ≤ t ∧ Y ω (u (S ω)) ≤ b-a} = P {ω | S ω ≤ t ∧ -Y ω (u (S ω)) ≤ b-a} at h
  refine (measure_congr ?_).trans (h.trans (measure_congr ?_))
  · filter_upwards [hTS] with ω hω
    change (T ω ≤ t ∧ Y ω (u (T ω)) ≤ b-a) = _
    rw [hω]
  · filter_upwards [hTS] with ω hω
    change _ = (T ω ≤ t ∧ -Y ω (u (T ω)) ≤ b-a)
    rw [hω]

/-- Full source proof chain through the centered and reflected stopped
increments. The two random-time evaluations are made only on {T≤t}. -/
theorem english_reflection_probability_chain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (hm : ∀ r, Measurable (B r)) (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ a) (t : ℝ≥0) :
    let T := brownianLevelHittingTime B a
    let Y := scalarBrownianStoppedShift B T
    let p := P {ω | a ≤ pathSupremum (B := B) t ω ∧ B t ω ≤ b}
    let q := P {ω | T ω ≤ t ∧ B t ω ≤ b}
    let r := P {ω | T ω ≤ t ∧ Y ω (t-(T ω).toNNReal) ≤ b-a}
    let s := P {ω | T ω ≤ t ∧ -Y ω (t-(T ω).toNNReal) ≤ b-a}
    let u := P {ω | T ω ≤ t ∧ -(B t ω-a) ≤ b-a}
    let v := P {ω | T ω ≤ t ∧ 2*a-b ≤ B t ω}
    let w := P {ω | 2*a-b ≤ B t ω}
    (∀ᵐ ω ∂P, T ω ≤ t → Y ω (t-(T ω).toNNReal) = B t ω-a) ∧
      p=q ∧ q=r ∧ r=s ∧ s=u ∧ u=v ∧ v=w := by
  let T := brownianLevelHittingTime B a
  let Y := scalarBrownianStoppedShift B T
  have hgeom := english_reflection_event_geometry P B hB a b ha hb t
  have hrec : ∀ᵐ ω ∂P, T ω ≤ t → Y ω (t-(T ω).toNNReal) = B t ω-a :=
    (brownianLevelHittingTime_finite_ae hB hm).mono (fun ω h ht =>
      (scalarBrownianStoppedShift_reconstruct B T ω t ht).trans (by rw [(h a).2]))
  have hqr : P {ω | T ω ≤ t ∧ B t ω ≤ b} =
      P {ω | T ω ≤ t ∧ Y ω (t-(T ω).toNNReal) ≤ b-a} := by
    apply measure_congr
    filter_upwards [hrec] with ω h
    apply propext
    constructor <;> rintro ⟨ht,hv⟩ <;> refine ⟨ht,?_⟩
    · rw [h ht]; linarith
    · rw [h ht] at hv; linarith
  have hsu : P {ω | T ω ≤ t ∧ -Y ω (t-(T ω).toNNReal) ≤ b-a} =
      P {ω | T ω ≤ t ∧ -(B t ω-a) ≤ b-a} := by
    apply measure_congr
    filter_upwards [hrec] with ω h
    apply propext
    exact and_congr_right (fun ht => by rw [h ht])
  have huv : {ω | T ω ≤ t ∧ -(B t ω-a) ≤ b-a} = {ω | T ω ≤ t ∧ 2*a-b ≤ B t ω} := by
    ext ω; constructor <;> rintro ⟨ht,h⟩ <;> exact ⟨ht,by linarith⟩
  have hvw : P {ω | T ω ≤ t ∧ 2*a-b ≤ B t ω} = P {ω | 2*a-b ≤ B t ω} :=
    measure_congr (hgeom.mono (fun ω h => propext ⟨And.right,fun hv => ⟨h.2.2.2.2 hv,hv⟩⟩))
  have hpq : P {ω | a ≤ pathSupremum (B := B) t ω ∧ B t ω ≤ b} = P {ω | T ω ≤ t ∧ B t ω ≤ b} :=
    measure_congr (hgeom.mono (fun ω h => propext (and_congr_left fun _ => h.1.symm)))
  exact ⟨hrec,hpq,hqr,english_hit_random_lag_symmetry P B hB hm a b t,hsu,congrArg P huv,hvw⟩

/-- All equalities in the last source display, including the exact failure
of its two-closed-events partition at t=a=0. -/
theorem english_reflection_closed_tail_chain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (hm : ∀ r, Measurable (B r)) (t : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) :
    let S := P {ω | a ≤ pathSupremum (B := B) t ω}
    let L := P {ω | a ≤ pathSupremum (B := B) t ω ∧ B t ω ≤ a}
    let R := P {ω | a ≤ pathSupremum (B := B) t ω ∧ a ≤ B t ω}
    let q := P {ω | a ≤ B t ω}
    let v := P {ω | B t ω ≤ -a}
    let w := P {ω | a ≤ |B t ω|}
    (S=L+R ↔ 0<t ∨ 0<a) ∧ L=q ∧ R=q ∧ q=v ∧ S=w ∧ (q+v=w ↔ 0<t ∨ 0<a) := by
  dsimp only
  have hl := ((english_original_reflection_principle P B hB hm t).1 a a ha le_rfl).2
  rw [show 2*a-a = a by ring] at hl
  have hr : P {ω | a ≤ pathSupremum (B := B) t ω ∧ a ≤ B t ω} = P {ω | a ≤ B t ω} :=
    measure_congr (hB.cont.mono (fun ω h => propext ⟨And.right,
      fun hh => ⟨hh.trans (brownian_eval_le_pathSupremum B ω t h),hh⟩⟩))
  have hq := brownian_eval_symmetric_tails hB hm t a
  have hw := (english_hit_cutoff_equalities P B hB hm a t).2.1
  have hd : (P {ω | a ≤ pathSupremum (B := B) t ω} =
      P {ω | a ≤ pathSupremum (B := B) t ω ∧ B t ω ≤ a} +
      P {ω | a ≤ pathSupremum (B := B) t ω ∧ a ≤ B t ω}) ↔ 0<t ∨ 0<a := by
    constructor
    · intro h
      by_contra! hf
      obtain rfl : t = 0 := le_antisymm hf.1 zero_le
      obtain rfl : a = 0 := le_antisymm hf.2 ha
      have hfull : P {ω | (0:ℝ) ≤ B 0 ω} = 1 := by
        have he : {ω | (0:ℝ) ≤ B 0 ω} =ᵐ[P] univ := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero.mono
          (fun ω hz => propext ⟨fun _ => trivial,fun _ => hz.ge⟩)
        rw [measure_congr he, measure_univ]
      have habs : P {ω | (0:ℝ) ≤ |B 0 ω|} = 1 := by
        rw [show {ω | (0:ℝ) ≤ |B 0 ω|} = univ from eq_univ_of_forall (fun ω => abs_nonneg (B 0 ω)), measure_univ]
      rw [hl,hr,hw,hfull,habs] at h
      norm_num at h
    · intro hp
      let Q := P.completion
      let := brownian_completion_isProbability P
      have hc := brownian_completion_isBrownian P hB
      have hmQ := brownian_completion_eval_measurable P B hm
      have hn : Q {ω | B t ω = a} = 0 := by
        rcases hp with ht | ha'
        · exact brownian_positive_time_no_atom hc t ht a
        · by_cases hz : t = 0
          · subst t
            have h : ∀ᵐ ω ∂P, B 0 ω ≠ a := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero.mono (fun _ h => h ▸ ha'.ne)
            change P {ω | B 0 ω = a} = 0
            simpa only [not_not] using ae_iff.mp h
          · exact brownian_positive_time_no_atom hc t (lt_of_le_of_ne zero_le (Ne.symm hz)) a
      exact measure_closed_endpoint_partition_of_no_atom Q _
        (measurableSet_le measurable_const (brownian_pathSupremum_measurable Q B hmQ hc.cont t))
        (B t) (hmQ t) a hn
  refine ⟨hd,hl,hr,hq.symm,hw,?_⟩
  rw [hl,hr,hw] at hd
  simpa only [hq,eq_comm] using hd

end ProSto.Brownian
