import ProSto.Brownian.ItoSourceProgressiveTimeRepresentative

/-! A genuine raw adapted nonnegative extended energy clock, derived from
an actual progressive time representative. It is monotone on every raw
path and finite locally on one full event for source càdlàg paths. No
expected-energy or desired clock/filtration contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def sourceItoLocalEnergy (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ r in Ioc 0 (T : ℝ), ENNReal.ofReal ((sourceItoProgressiveRepresentative H (Real.toNNReal r) ω)^2)

lemma sourceItoLocalEnergy_zero (H : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    sourceItoLocalEnergy H 0 ω=0 := by simp [sourceItoLocalEnergy]

lemma sourceItoLocalEnergy_monotone (H : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    Monotone (fun t => sourceItoLocalEnergy H t ω) := by
  intro s t hst
  exact lintegral_mono_set (Ioc_subset_Ioc_right (show (s : ℝ) ≤ (t : ℝ) from hst))

lemma sourceItoLocalEnergy_adapted (F : Filtration ℝ≥0 mΩ)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) : Adapted F (sourceItoLocalEnergy H) := by
  have hp := sourceItoProgressiveRepresentative_progressive F H hH
  intro t
  letI : MeasurableSpace Ω := F t
  have hclock : Measurable (fun r : ℝ => (⟨min (Real.toNNReal r) t,show min (Real.toNNReal r) t ≤ t from min_le_right _ _⟩ : Iic t)) :=
    (measurable_real_toNNReal.min measurable_const).subtype_mk
  have hpair : Measurable (fun p : ℝ × Ω =>
      ((⟨min (Real.toNNReal p.1) t,show min (Real.toNNReal p.1) t ≤ t from min_le_right _ _⟩ : Iic t),p.2)) :=
    (hclock.comp measurable_fst).prodMk measurable_snd
  have hm := (hp t).measurable.comp hpair
  have hi := (ENNReal.measurable_ofReal.comp (hm.pow_const 2)).lintegral_prod_left'
    (μ := (volume : Measure ℝ).restrict (Ioc 0 (t : ℝ)))
  convert hi using 1
  funext ω
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  change ENNReal.ofReal ((sourceItoProgressiveRepresentative H (Real.toNNReal r) ω)^2) =
    ENNReal.ofReal ((sourceItoProgressiveRepresentative H (min (Real.toNNReal r) t) ω)^2)
  rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hr.2)]

lemma sourceItoLocalEnergy_eq_pathwiseEnergy (H : ℝ≥0 → Ω → ℝ)
    (ω : Ω) (hc : IsCadlag (fun t => H t ω)) (T : ℝ≥0) :
    sourceItoLocalEnergy H T ω=itoSourcePathwiseEnergy H T ω := by
  apply lintegral_congr_ae
  filter_upwards [sourceItoProgressiveRepresentative_path_time_ae H ω hc T] with r hr
  rw [hr]

/-- Local pathwise energy and the raw adapted clock agree simultaneously
at every horizon on one full event, without moment assumptions. -/
theorem sourceItoLocalEnergy_source_ae
    (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      sourceItoLocalEnergy H T ω=itoSourcePathwiseEnergy H T ω ∧
      sourceItoLocalEnergy H T ω < ∞ := by
  filter_upwards [hc] with ω hω T
  have he := sourceItoLocalEnergy_eq_pathwiseEnergy H ω hω T
  exact ⟨he,he ▸ itoSource_cadlag_pathwiseEnergy_finite (fun t => H t ω) hω T⟩

end
end ProSto.Brownian
