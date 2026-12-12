import ProSto.Brownian.BmStrongMarkovAECompanion
import ProSto.Brownian.StoppedKernelAveraging
import Mathlib.Probability.ConditionalProbability

/-! Conditional averaging of the actual uncentered finite observations after
a possibly infinite Brownian stopping time, as in the archived English proof. -/
open MeasureTheory ProbabilityTheory Filter Set ProSto.Poisson
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Brownian

/-- Coordinatewise decomposition of the finite future on every finite-time
sample; under ordinary positive-probability conditioning its increment tuple
is independent of the entire stopping field. -/
theorem english_stopped_restart_vector_decomposition {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hB : IsSourceFilteredBrownian d P F B)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (u : Fin n → ℝ≥0) :
    let H := {ω | T ω < ∞}
    let V := fun ω i => sourceBrownianStoppedShift B T ω (u i)
    let X := sourceBrownianStoppedValue B T
    (∀ ω ∈ H, (fun i => B ((T ω).toNNReal+u i) ω) = V ω + fun _ => X ω) ∧
    (0 < P H → Indep (MeasurableSpace.comap V inferInstance)
      (sourcePoissonStoppingSigma F T hT) (cond P H)) ∧
    AEStronglyMeasurable[sourcePoissonStoppingSigma F T hT] X P := by
  refine ⟨fun ω h => ?_,fun h => ?_,sourceBrownianStoppedValue_aestronglyMeasurable_stopping P F B
    hB.adapted hB.continuous_ae T hT⟩
  · have hh : T ω ≠ ∞ := (show T ω < ∞ from h).ne
    funext i
    simp [sourceBrownianStoppedShift,sourceBrownianStoppedValue,sourceBrownianStoppedFuture,hh]
  · have he : Measurable (fun p : ℝ≥0 → Fin d → ℝ => fun i => p (u i)) :=
      Measurable.of_eval (fun i => measurable_pi_apply (u i))
    apply indep_of_indep_of_le_left (bm_strong_markov_ae_companion d P F B hB T hT h).2.2.2.2.1
    simpa only [MeasurableSpace.comap_comp,Function.comp_def] using
      (MeasurableSpace.comap_mono (g := sourceBrownianStoppedShift B T) he.comap_le)

/-- Condition on the stopping sigma-field before restricting to positive-mass
atoms. An indicator handles arbitrary finite-time event mass, including zero. -/
theorem english_stopped_restart_conditional_average {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hB : IsSourceFilteredBrownian d P F B)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (u : Fin n → ℝ≥0)
    (f : (Fin n → Fin d → ℝ) → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ p, ‖f p‖ ≤ C) :
    let H := {ω | T ω < ∞}
    let W := fun ω => f (fun i => B ((T ω).toNNReal + u i) ω)
    let K := fun x : Fin d → ℝ => ∫ z, f (fun i => x + B (u i) z) ∂P
    Measurable K ∧
    P[H.indicator W | sourcePoissonStoppingSigma F T hT] =ᵐ[P]
      H.indicator (fun ω => K (sourceBrownianStoppedValue B T ω)) := by
  classical
  let G := sourcePoissonStoppingSigma F T hT
  let : MeasurableSpace Ω := mΩ
  let H := {ω | T ω < ∞}
  let X := sourceBrownianStoppedValue B T
  let Y := sourceBrownianStoppedShift B T
  let k := fun p : (Fin d → ℝ) × (ℝ≥0 → Fin d → ℝ) => f (fun i => p.1 + p.2 (u i))
  have hk : Measurable k := hf.comp (Measurable.of_eval (fun i =>
    measurable_fst.add ((measurable_pi_apply (u i)).comp measurable_snd)))
  have hmB (t : ℝ≥0) : Measurable (B t) := (hB.adapted t).mono (F.le t) le_rfl
  let L := fun ω t => B t ω
  have hL : Measurable L := Measurable.of_eval hmB
  let μ := P.map L
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  let g := fun x : Fin d → ℝ => ∫ z, k (x,z) ∂μ
  have hg : Measurable g := hk.stronglyMeasurable.integral_prod_right'.measurable
  have hg_eq (x : Fin d → ℝ) : g x = ∫ z, f (fun i => x+B (u i) z) ∂P :=
    integral_map (f := fun z => k (x,z)) hL.aemeasurable (hk.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hX := sourceBrownianStoppedValue_aestronglyMeasurable_stopping P F B hB.adapted hB.continuous_ae T hT
  obtain ⟨x,hxm,hxe⟩ := hX
  have hH : MeasurableSet[G] H := by
    apply sourceBrownian_mathlib_stoppingSigma_le F T hT
    simpa only [univ_inter] using sourcePoisson_stoppingSigma_finite_transfer F T hT univ MeasurableSet.univ
  have hY := sourceBrownianStoppedShift_aemeasurable P B hmB hB.continuous_ae T hT.measurable'
  have hpath : sourceBrownianDeterministicShift B 0 =ᵐ[P] L := hB.zero_ae.mono (fun ω h => by
    funext r; simp [sourceBrownianDeterministicShift,L,h])
  have hLaw (A : Set Ω) (hA : MeasurableSet[G] A) :
      (P.restrict (A ∩ H)).map Y = P (A ∩ H) • μ := by
    rw [filtered_stationary_stopped_shift_restricted_law P F B hB.adapted hB.continuous_ae
      (sourceBrownianGaussian d) hB.increment_indep_le hB.increment_law_le T hT A hA,Measure.map_congr hpath]
  have hce := stopped_kernel_bounded_average G P (sourcePoissonStoppingSigma_le F T hT) H hH x
    hxm.measurable Y hY μ hLaw k hk C (fun _ => hb _)
  refine ⟨(funext hg_eq) ▸ hg,?_⟩
  have hin : H.indicator (fun ω => f (fun i => B ((T ω).toNNReal + u i) ω)) =ᵐ[P]
      H.indicator (fun ω => k (x ω,Y ω)) := by
    filter_upwards [hxe] with ω hω
    by_cases hh : ω ∈ H
    · have hn : T ω ≠ ∞ := (show T ω < ∞ from hh).ne
      rw [indicator_of_mem hh,indicator_of_mem hh,← hω]
      congr 1
      funext i
      simp [Y,sourceBrownianStoppedShift,sourceBrownianStoppedValue,sourceBrownianStoppedFuture,hn]
    · rw [indicator_of_notMem hh,indicator_of_notMem hh]
  refine (condExp_congr_ae hin).trans (hce.trans ?_)
  filter_upwards [hxe] with ω hω
  by_cases hh : ω ∈ H
  · rw [indicator_of_mem hh,indicator_of_mem hh,← hω]
    exact hg_eq _
  · rw [indicator_of_notMem hh,indicator_of_notMem hh]

/-- Disintegration for arbitrary Borel sets of the stopped state. At every
positive-mass point the ordinary event-conditioned expectation equals the same
restart formula evaluated at that point. -/
theorem english_stopped_restart_borel_disintegration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d n : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hB : IsSourceFilteredBrownian d P F B)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime F T) (u : Fin n → ℝ≥0)
    (f : (Fin n → Fin d → ℝ) → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ p, ‖f p‖ ≤ C) :
    let H := {ω | T ω < ∞}
    let X := sourceBrownianStoppedValue B T
    let W := fun ω => f (fun i => B ((T ω).toNNReal + u i) ω)
    let K := fun x : Fin d → ℝ => ∫ z, f (fun i => x + B (u i) z) ∂P
    (∀ D : Set (Fin d → ℝ), MeasurableSet D →
      (∫ ω in (X ⁻¹' D) ∩ H, W ω ∂P) = ∫ ω in (X ⁻¹' D) ∩ H, K (X ω) ∂P) ∧
    ∀ x : Fin d → ℝ, 0 < P ((X ⁻¹' {x}) ∩ H) →
      (∫ ω, W ω ∂cond P ((X ⁻¹' {x}) ∩ H)) = K x := by
  classical
  let H := {ω | T ω < ∞}
  let X := sourceBrownianStoppedValue B T
  let W := fun ω => f (fun i => B ((T ω).toNNReal + u i) ω)
  let K := fun x : Fin d → ℝ => ∫ z, f (fun i => x + B (u i) z) ∂P
  let G := sourcePoissonStoppingSigma F T hT
  let : MeasurableSpace Ω := mΩ
  have hG := sourcePoissonStoppingSigma_le F T hT
  have hH : MeasurableSet H := by
    change MeasurableSet {ω | T ω < ∞}
    rw [sourcePoisson_finite_stop_union]
    exact MeasurableSet.iUnion (fun n => F.le _ _ (hT (n : ℝ≥0)))
  have hX := sourceBrownianStoppedValue_aestronglyMeasurable_stopping P F B hB.adapted hB.continuous_ae T hT
  obtain ⟨x,hxm,hxe⟩ := hX
  have hmB (t : ℝ≥0) : Measurable (B t) := (hB.adapted t).mono (F.le t) le_rfl
  have hU := sourceBrownianStoppedFuture_aemeasurable P B hmB hB.continuous_ae T hT.measurable'
  have hφ : Measurable (fun p : ℝ≥0 → Fin d → ℝ => f (fun i => p (u i))) :=
    hf.comp (Measurable.of_eval (fun i => measurable_pi_apply (u i)))
  have hW : Integrable (H.indicator W) P := by
    let W' := fun ω => f (fun i => sourceBrownianStoppedFuture B T ω (u i))
    have hW' : Integrable W' P := Integrable.of_bound (hφ.comp_aemeasurable hU).aestronglyMeasurable C
      (Eventually.of_forall fun _ => hb _)
    apply (hW'.indicator hH).congr
    apply Eventually.of_forall
    intro ω
    by_cases h : ω ∈ H
    · simp [h,W,W',sourceBrownianStoppedFuture,(show T ω < ∞ from h).ne]
    · simp [h]
  have hh := (english_stopped_restart_conditional_average P F B hB T hT u f hf C hb).2
  have hpre (D : Set (Fin d → ℝ)) : X ⁻¹' D =ᵐ[P] x ⁻¹' D := by
    filter_upwards [hxe] with ω hω
    change X ω = x ω at hω
    exact Iff.of_eq (congrArg (· ∈ D) hω)
  have hD (D : Set (Fin d → ℝ)) (hd : MeasurableSet D) :
      (∫ ω in (X ⁻¹' D) ∩ H, W ω ∂P) = ∫ ω in (X ⁻¹' D) ∩ H, K (X ω) ∂P := by
    let A := x ⁻¹' D
    have hA : MeasurableSet[G] A := hd.preimage hxm.measurable
    have hset : (X ⁻¹' D) ∩ H =ᵐ[P] A ∩ H := (hpre D).inter .rfl
    apply (setIntegral_congr_set hset).trans
    refine Eq.trans ?_ (setIntegral_congr_set hset.symm)
    rw [← setIntegral_indicator hH,← setIntegral_indicator hH]
    exact (setIntegral_condExp hG hW hA).symm.trans (integral_congr_ae (ae_restrict_of_ae hh))
  refine ⟨hD,fun z hp => ?_⟩
  let A := (X ⁻¹' {z}) ∩ H
  have hAnull : NullMeasurableSet A P :=
    (((hxm.measurable.mono hG le_rfl) (measurableSet_singleton z)).nullMeasurableSet.congr
      (hpre {z}).symm).inter hH.nullMeasurableSet
  have hconst : (∫ ω in A, K (X ω) ∂P) = P.real A * K z := by
    have ha : ∀ᵐ ω ∂P.restrict A, X ω = z :=
      (ae_restrict_mem₀ hAnull).mono (fun ω hω => hω.1)
    rw [integral_congr_ae (ha.mono (fun ω h => congrArg K h)),setIntegral_const,smul_eq_mul]
  change (∫ ω, W ω ∂cond P A) = K z
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    hD {z} (measurableSet_singleton z), hconst]
  change (P.real A)⁻¹ * (P.real A * K z) = K z
  have hp' : P.real A ≠ 0 := (ENNReal.toReal_pos hp.ne' (measure_ne_top P A)).ne'
  exact inv_mul_cancel_left₀ hp' _

/-- At the deterministic stop zero a nonzero state has zero probability. For
the constant test one ordinary event conditioning and the restart value
therefore give different answers at this point. -/
theorem english_stopped_restart_null_state_counterexample {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin 1 → ℝ) (hB : IsSourceFilteredBrownian 1 P F B) :
    let T : Ω → ℝ≥0∞ := fun _ => 0
    let A := {ω | T ω < ∞ ∧ B (T ω).toNNReal ω 0 = 1}
    P A = 0 ∧ (∫ _ : Ω, (1:ℝ) ∂cond P A) = 0 ∧ (∫ _ : Ω, (1:ℝ) ∂P) = 1 := by
  have ha : ∀ᵐ ω ∂P, B 0 ω 0 ≠ 1 := hB.zero_ae.mono (fun ω h => by simp [h])
  have hz : P {ω | B 0 ω 0 = 1} = 0 := by simpa only [not_not] using ae_iff.mp ha
  simp [ProbabilityTheory.cond,hz]

end ProSto.Brownian

