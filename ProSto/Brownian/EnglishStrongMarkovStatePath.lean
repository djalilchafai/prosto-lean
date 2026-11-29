import ProSto.Brownian.EnglishStrongMarkovArchivedRestart

/-! Full uncentered path restarting from a positive-mass stopped state on
the original filtered Brownian space, including an incomplete filtration. -/
open MeasureTheory ProbabilityTheory Set Filter ProSto.Poisson
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem english_stopped_state_uncentered_path {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hB : IsSourceFilteredBrownian d P F B)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (v : Fin d → ℝ) :
    let D := {ω | T ω < ∞ ∧ sourceBrownianStoppedValue B T ω = v}
    let Z := sourceBrownianStoppedFuture B T
    let ν := P.map (fun ω t => v + B t ω)
    (∀ A : Set Ω, MeasurableSet[sourcePoissonStoppingSigma F T hT] A →
      (P.restrict (A ∩ D)).map Z = P (A ∩ D) • ν) ∧
    (0 < P D → HasLaw Z ν (cond P D) ∧
      Indep (MeasurableSpace.comap Z inferInstance) (sourcePoissonStoppingSigma F T hT) (cond P D) ∧
      (∀ᵐ ω ∂cond P D, Z ω 0 = v ∧ Continuous (Z ω))) := by
  classical
  let H := {ω | T ω < ∞}
  let G := sourcePoissonStoppingSigma F T hT
  let : MeasurableSpace Ω := mΩ
  let X := sourceBrownianStoppedValue B T
  let D := {ω | T ω < ∞ ∧ X ω = v}
  let Y := sourceBrownianStoppedShift B T
  let Z := sourceBrownianStoppedFuture B T
  let L := fun ω t => B t ω
  let S := fun p : ℝ≥0 → Fin d → ℝ => fun t => v+p t
  let ν := P.map (S ∘ L)
  have hm (t : ℝ≥0) := (hB.adapted t).mono (F.le t) le_rfl
  have hZ := sourceBrownianStoppedFuture_aemeasurable P B hm hB.continuous_ae T hT.measurable'
  have hY := sourceBrownianStoppedShift_aemeasurable P B hm hB.continuous_ae T hT.measurable'
  have hS : Measurable S := Measurable.of_eval fun t => measurable_const.add (measurable_pi_apply t)
  have hL : Measurable L := Measurable.of_eval hm
  have hG := sourcePoissonStoppingSigma_le F T hT
  have hH : MeasurableSet H := by
    change MeasurableSet {ω | T ω < ∞}
    rw [sourcePoisson_finite_stop_union]
    exact MeasurableSet.iUnion fun n => F.le _ _ (hT (n : ℝ≥0))
  obtain ⟨x,hxm,hxe⟩ := sourceBrownianStoppedValue_aestronglyMeasurable_stopping P F B hB.adapted hB.continuous_ae T hT
  let E := {ω | x ω = v}
  have hE : MeasurableSet[G] E := (measurableSet_singleton v).preimage hxm.measurable
  have hd : D =ᵐ[P] E ∩ H := by
    filter_upwards [hxe] with ω hω
    change (T ω < ∞ ∧ sourceBrownianStoppedValue B T ω = v) = (x ω = v ∧ T ω < ∞)
    rw [hω,and_comm]
  have hMe : MeasurableSet (E ∩ H) := (hG _ hE).inter hH
  have hNull : NullMeasurableSet D P := hMe.nullMeasurableSet.congr hd.symm
  have hpath : sourceBrownianDeterministicShift B 0 =ᵐ[P] L :=
    hB.zero_ae.mono fun ω h => by funext u; simp [sourceBrownianDeterministicShift,L,h]
  have hraw (A : Set Ω) (hA : MeasurableSet[G] A) :
      (P.restrict (A ∩ D)).map Z = P (A ∩ D) • ν := by
    have hn : NullMeasurableSet (A ∩ D) P := (hG _ hA).nullMeasurableSet.inter hNull
    have hz : Z =ᵐ[P.restrict (A ∩ D)] (S ∘ Y) := by
      filter_upwards [ae_restrict_mem₀ hn] with ω hω
      have hx : sourceBrownianStoppedValue B T ω = v := hω.2.2
      funext t
      change sourceBrownianStoppedFuture B T ω t = v +
        (sourceBrownianStoppedFuture B T ω t - sourceBrownianStoppedValue B T ω)
      rw [hx,add_sub_cancel]
    have he : A ∩ D =ᵐ[P] (A ∩ E) ∩ H := by simpa only [inter_assoc] using EventuallyEqSet.inter (.rfl (s := A)) hd
    rw [Measure.map_congr hz,← hS.aemeasurable.map_map_of_aemeasurable hY.restrict,
      Measure.restrict_congr_set he, measure_congr he,
      filtered_stationary_stopped_shift_restricted_law P F B hB.adapted hB.continuous_ae
        (sourceBrownianGaussian d) hB.increment_indep_le hB.increment_law_le T hT (A ∩ E) (hA.inter hE),
      Measure.map_congr hpath,Measure.map_smul,Measure.map_map hS hL]
    exact hS.aemeasurable
  refine ⟨hraw,fun hp => ?_⟩
  have hp' : P (E ∩ H) ≠ 0 := by rw [← measure_congr hd]; exact hp.ne'
  have he (A : Set Ω) : A ∩ (E ∩ H) =ᵐ[P] A ∩ D := EventuallyEqSet.inter (.rfl (s := A)) hd.symm
  have hpraw (A : Set Ω) (hA : MeasurableSet[G] A) :
      (P.restrict (A ∩ (E ∩ H))).map Z = P (A ∩ (E ∩ H)) • ν := by
    rw [Measure.restrict_congr_set (he A),measure_congr (he A)]
    exact hraw A hA
  have hq : cond P D = cond P (E ∩ H) := by
    simp only [ProbabilityTheory.cond,measure_congr hd,Measure.restrict_congr_set hd]
  have h := brownian_conditional_independence_of_restricted_maps G P hG (E ∩ H) hMe Z hZ ν hpraw hp'
  refine ⟨hq ▸ h.1,hq ▸ h.2,?_⟩
  have hmem : ∀ᵐ ω ∂cond P D, ω ∈ D := by
    apply Measure.ae_smul_measure
    exact ae_restrict_mem₀ hNull
  filter_upwards [hmem,ProbabilityTheory.cond_absolutelyContinuous.ae_le hB.continuous_ae] with ω hω hc
  have hn : T ω ≠ ∞ := hω.1.ne
  refine ⟨hω.2,?_⟩
  change Continuous (fun t => if T ω = ∞ then 0 else B ((T ω).toNNReal+t) ω)
  simp only [ite_eq_right hn]
  exact hc.comp ((continuous_const (y := (T ω).toNNReal)).add continuous_id)

end ProSto.Brownian
