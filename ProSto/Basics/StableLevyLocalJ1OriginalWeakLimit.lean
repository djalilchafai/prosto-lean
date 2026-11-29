import ProSto.Basics.StableLevyLocalJ1ActualTrajectories

/-! Actual whole-half-line weak convergence in the derived exponentially
weighted normalized-restriction metric. This theorem does not yet identify
that topology with the standard physical-time local J1 metric, and does
not establish the separate literal polygonal M1 conclusion. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_original_step_integral_local_J1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) :
    TendstoInDistribution (fun n => stableLevyOriginalLocalJ1Trajectory X μ a n) atTop
      (stableLevyCanonicalLocalJ1Trajectory α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one)
      (fun _ => P) (stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one) := by
  let W := stableLevyCanonicalLocalJ1Trajectory α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one
  let R := stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one
  let A := fun n => stableLevyOriginalLocalJ1Trajectory X μ a n
  let stop := fun k : ℕ => fun x : StableLevyLocalJ1Path => stableLevyLocalJ1StoppedExtension
    ((k : ℝ≥0)+1) (by positivity) (stableLevyLocalJ1Restriction x ((k : ℝ≥0)+1))
  have hW : Measurable W := stableLevyCanonicalLocalJ1Trajectory_measurable _ _ _ _ _ _
  have hA (n : ℕ) : Measurable (A n) := stableLevyOriginalLocalJ1Trajectory_measurable X hm μ a n
  have hY (k n : ℕ) : Measurable (fun ω => stop k (A n ω)) := by
    apply (stableLevyLocalJ1StoppedExtension_continuous _ _).measurable.comp
    exact stableLevyOriginalJ1Trajectory_measurable X hm μ a n _
  have hZ (k : ℕ) : Measurable (fun z => stop k (W z)) := by
    apply (stableLevyLocalJ1StoppedExtension_continuous _ _).measurable.comp
    exact stableLevyCanonicalJ1Trajectory_measurable _ _ _ _ _ _ _
  have hEach (k : ℕ) : TendstoInDistribution (fun n ω => stop k (A n ω)) atTop
      (fun z => stop k (W z)) (fun _ => P) R := by
    exact TendstoInDistribution.continuous_comp
      (stableLevyLocalJ1StoppedExtension_continuous ((k : ℝ≥0)+1) (by positivity))
      (stableDomain_original_step_all_finite_horizons_J1 P X hm μ hi hl h a ha ((k : ℝ≥0)+1))
  have hTarget : TendstoInDistribution (fun k z => stop k (W z)) atTop W (fun _ => R) R :=
    tendstoInDistribution_of_ae_tendsto (fun k => (hZ k).aemeasurable) hW.aemeasurable
      (Eventually.of_forall (fun z => stableLevyLocalJ1_stopped_tendsto (W z)))
  apply stableLevy_distribution_vanishing_cutoff (fun _ => P) (fun _ => R) R A
    (fun k n ω => stop k (A n ω)) (fun k z => stop k (W z)) W hA hY hEach hTarget
  intro r hr
  have hexp : Tendsto (fun k : ℕ => Real.exp (-((k : ℝ)+1))) atTop (𝓝 0) := by
    have hk : Tendsto (fun k : ℕ => (k : ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hk)
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_order.mp hexp).2 r hr)
  refine ⟨K,fun k hk => Eventually.of_forall (fun n => ?_)⟩
  have he : {ω | r < dist (A n ω) (stop k (A n ω))} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hω
    have hb := stableLevyLocalJ1_stopped_distance_bound ((k : ℝ≥0)+1) (by positivity) (A n ω)
    rw [dist_comm] at hb
    have hc : Real.exp (-(((k : ℝ≥0)+1 : ℝ≥0) : ℝ)) < r := hK k hk
    exact (not_lt_of_ge (hb.trans hc.le)) hω
  rw [he,measure_empty]
  exact bot_le

end ProSto.Basics
