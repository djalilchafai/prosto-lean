import ProSto.Brownian.SourceWienerContinuousMartingaleVersion
import ProSto.Brownian.SourceWienerIncrementEnergy

/-! The finite total deterministic energy clock of a Wiener integral. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian

def sourceWienerEnergyClock (f : SourceWienerHilbert) (t : ℝ≥0) : ℝ≥0 :=
  ⟨∫ r in Ioc (0:ℝ) t, (f r)^2, integral_nonneg fun _ => sq_nonneg _⟩

theorem source_wiener_past_gram (f : SourceWienerHilbert) (s t : ℝ≥0) :
    inner ℝ (sourceWienerPast s f) (sourceWienerPast t f) = sourceWienerEnergyClock f (min s t) := by
  rw [sourceWienerHilbert_inner_integral]
  change (∫ r, sourceWienerPast s f r * sourceWienerPast t f r ∂sourceWienerTimeMeasure) =
    ∫ r in Ioc (0:ℝ) (min s t : ℝ≥0), (f r)^2
  have hr := sourceWienerTimeMeasure_restrict_Ioc 0 (min s t)
  simp only [NNReal.coe_zero] at hr
  rw [← hr, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [sourceWienerPast_ae s f,sourceWienerPast_ae t f] with r hs ht
  rw [hs,ht]
  by_cases h : 0 < r <;> by_cases h₁ : r ≤ (s:ℝ) <;> by_cases h₂ : r ≤ (t:ℝ) <;>
    simp [Set.indicator,mem_Ioc, NNReal.coe_min, h,h₁,h₂,pow_two]

theorem source_wiener_energy_clock_properties (f : SourceWienerHilbert) :
    let A := sourceWienerEnergyClock f
    A 0 = 0 ∧ Continuous A ∧ Monotone A ∧
    (∀ t, (A t:ℝ) ≤ ‖f‖^2) ∧ Tendsto (fun t => (A t:ℝ)) atTop (𝓝 (‖f‖^2)) := by
  let μ := sourceWienerTimeMeasure
  let F := fun r : ℝ => (f r)^2
  let A := sourceWienerEnergyClock f
  let : NullSingletonClass μ := inferInstanceAs (NullSingletonClass (volume.restrict (Ici (0:ℝ))))
  have hF : Integrable F μ := (Lp.memLp f).integrable_sq
  have hA (t : ℝ≥0) : (A t:ℝ) = ∫ r in Ioc (0:ℝ) t, F r ∂μ := by
    have h := sourceWienerTimeMeasure_restrict_Ioc 0 t
    change (∫ r in Ioc (0:ℝ) t, F r ∂volume) = ∫ r in Ioc (0:ℝ) t, F r ∂sourceWienerTimeMeasure
    simpa only [NNReal.coe_zero] using (congrArg (fun ν : Measure ℝ => ∫ r, F r ∂ν) h).symm
  have htotal : (∫ r, F r ∂μ) = ‖f‖^2 := by
    rw [← real_inner_self_eq_norm_sq, sourceWienerHilbert_inner_integral]
    simp only [F,pow_two,μ,sourceWienerTimeMeasure]
  have hU : (⋃ t : ℝ≥0, Ioc (0:ℝ) t) = Ioi 0 := by
    ext r
    simp only [mem_iUnion,mem_Ioc,mem_Ioi]
    exact ⟨fun ⟨_,hr,_⟩ => hr, fun hr => ⟨⟨r,hr.le⟩,hr,le_rfl⟩⟩
  have ha : ∀ᵐ r ∂μ, 0 < r := by
    filter_upwards [show ∀ᵐ r ∂μ, r ∈ Ici (0:ℝ) from ae_restrict_mem measurableSet_Ici,
      show ∀ᵐ r ∂μ, r ≠ 0 from ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 0)] with r hr hn
    exact lt_of_le_of_ne hr hn.symm
  have hI : μ.restrict (Ioi (0:ℝ)) = μ := Measure.restrict_eq_self_of_ae_mem ha
  have hcont : Continuous (fun t : ℝ≥0 => (A t:ℝ)) := by
    have hprim := (hF.continuous_primitive (0:ℝ)).comp NNReal.continuous_coe
    apply hprim.congr
    intro t
    simpa only [Function.comp_apply, intervalIntegral.integral_of_le t.coe_nonneg] using (hA t).symm
  refine ⟨by change (⟨_,_⟩ : ℝ≥0) = 0; apply Subtype.ext; change (∫ r in Ioc (0:ℝ) 0, (f r)^2) = 0; simp, hcont.subtype_mk _, ?_, ?_, ?_⟩
  · intro s t hst
    change (A s:ℝ) ≤ (A t:ℝ)
    rw [hA,hA]
    exact setIntegral_mono_set hF.integrableOn (ae_of_all _ (fun _ => sq_nonneg _))
      (Ioc_subset_Ioc le_rfl (show (s:ℝ) ≤ t from hst)).eventuallySubset
  · intro t
    rw [hA, ← htotal]
    exact setIntegral_le_integral hF (ae_of_all _ (fun _ => sq_nonneg _))
  · have h := tendsto_setIntegral_of_monotone (fun t : ℝ≥0 => (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) t)))
      (fun s t hst => Ioc_subset_Ioc le_rfl (show (s:ℝ) ≤ t from hst)) hF.integrableOn
    rw [hU] at h
    change Tendsto _ atTop (𝓝 (∫ r, F r ∂μ.restrict (Ioi 0))) at h
    rw [hI,htotal] at h
    exact h.congr' (Eventually.of_forall (fun t => (hA t).symm))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))

theorem source_wiener_continuous_gaussian_clock (f : SourceWienerHilbert) :
    ∃ M : ℝ≥0 → Ω → ℝ, Martingale M (sourceWienerIntegralFiltration B hm) P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧
      (∀ t, M t =ᵐ[P] sourceWienerVariable P B hB (sourceWienerPast t f)) ∧
      IsGaussianProcess M P ∧ (∀ t, (∫ ω, M t ω ∂P) = 0) ∧
      (∀ s t, covariance (M s) (M t) P = sourceWienerEnergyClock f (min s t)) ∧
      ¬ IsBrownianReal M P := by
  let X := fun t => sourceWienerVariable P B hB (sourceWienerPast t f)
  obtain ⟨M,hM,_,he,hc,_⟩ := source_wiener_progressive_continuous_martingale P B hB hm f
  have hcov (s t : ℝ≥0) : covariance (M s) (M t) P = sourceWienerEnergyClock f (min s t) := by
    have h : covariance (M s) (M t) P = covariance (X s) (X t) P := by
      simp only [covariance, integral_congr_ae (he s),integral_congr_ae (he t)]
      apply integral_congr_ae
      filter_upwards [he s,he t] with ω hs ht
      rw [hs,ht]
    exact h.trans ((sourceWienerVariable_covariance P B hB _ _).trans (source_wiener_past_gram f s t))
  refine ⟨M,hM,hc,he,(sourceWienerVariable_isGaussianProcess P B hB (fun t => sourceWienerPast t f)).congr
    (fun t => (he t).symm), fun t => (integral_congr_ae (he t)).trans (sourceWienerVariable_integral P B hB _), hcov, ?_⟩
  intro hb
  let t : ℝ≥0 := ‖f‖₊^2 + 1
  have h := (hb.toIsPreBrownianReal.covariance_eval t t).symm.trans (hcov t t)
  simp only [min_self] at h
  have hle := (source_wiener_energy_clock_properties f).2.2.2.1 t
  change ‖f‖^2 + 1 = _ at h
  linarith

end ProSto.Brownian
