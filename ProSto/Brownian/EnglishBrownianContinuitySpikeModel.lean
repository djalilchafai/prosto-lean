import ProSto.Brownian.EnglishBrownianContinuityClauses

/-! A random single-time spike of the actual source Wiener construction.
The spike clock is strictly after1 and is known from the actual time1 value.
Each deterministic time is unchanged almost surely; no common null set is
assumed and no path-continuity contract is imposed on the spiked process. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

abbrev EnglishBrownianSpikeSample := BrownianSourceVectorSample 1
abbrev englishBrownianSpikeLaw := brownianSourceVectorProbability 1
abbrev englishBrownianSpikeFiltration := brownianSourceVectorFiltration 1

def englishBrownianSpikeClock (ω : EnglishBrownianSpikeSample) : ℝ≥0 :=
  ⟨1 + Real.exp (brownianSourceVectorModel 1 1 ω 0), by positivity⟩

theorem englishBrownianSpikeClock_gt_one (ω : EnglishBrownianSpikeSample) :
    1 < englishBrownianSpikeClock ω := by
  change (1:ℝ) < 1 + Real.exp _
  exact lt_add_of_pos_right _ (Real.exp_pos _)

def englishBrownianSpiked (t : ℝ≥0) (ω : EnglishBrownianSpikeSample) : Fin 1 → ℝ :=
  brownianSourceVectorModel 1 t ω + englishBrownianSingleSpike (englishBrownianSpikeClock ω) t

theorem englishBrownianSpikeClock_ne_ae (t : ℝ≥0) :
    ∀ᵐ ω ∂englishBrownianSpikeLaw, t ≠ englishBrownianSpikeClock ω := by
  have hl : HasLaw (fun ω => brownianSourceVectorModel 1 1 ω 0) (gaussianReal 0 1)
      englishBrownianSpikeLaw :=
    brownianSourceScalarModel_time_one_law.comp
      (measurePreserving_eval (fun _ : Fin 1 => preBrownianNormalProduct) 0).hasLaw
  letI := nullSingletonClass_gaussianReal (μ := 0) (show (1 : ℝ≥0) ≠ 0 by norm_num)
  have hz : englishBrownianSpikeLaw {ω | brownianSourceVectorModel 1 1 ω 0 = Real.log ((t:ℝ)-1)} = 0 := by
    have h := hl.measure_eq (p := fun x => x = Real.log ((t:ℝ)-1)) (by measurability)
    simpa using h
  have hn : ∀ᵐ ω ∂englishBrownianSpikeLaw,
      brownianSourceVectorModel 1 1 ω 0 ≠ Real.log ((t:ℝ)-1) := by
    rw [ae_iff]
    simpa using hz
  filter_upwards [hn] with ω hω
  intro ht
  have he : (t:ℝ)-1 = Real.exp (brownianSourceVectorModel 1 1 ω 0) := by
    rw [ht]
    change 1 + Real.exp _ - 1 = _
    ring
  have hh := congrArg Real.log he
  rw [Real.log_exp] at hh
  exact hω hh.symm

theorem englishBrownianSpiked_fixed_time_ae (t : ℝ≥0) :
    englishBrownianSpiked t =ᵐ[englishBrownianSpikeLaw] brownianSourceVectorModel 1 t := by
  filter_upwards [englishBrownianSpikeClock_ne_ae t] with ω hω
  simp [englishBrownianSpiked,englishBrownianSingleSpike,hω]

theorem englishBrownianSpiked_adapted (t : ℝ≥0) :
    Measurable[englishBrownianSpikeFiltration t] (englishBrownianSpiked t) := by
  by_cases ht : t < 1
  · have he : englishBrownianSpiked t = brownianSourceVectorModel 1 t := by
      funext ω
      have hn : t ≠ englishBrownianSpikeClock ω := ne_of_lt (ht.trans (englishBrownianSpikeClock_gt_one ω))
      simp [englishBrownianSpiked,englishBrownianSingleSpike,hn]
    rw [he]
    exact (brownian_source_vector_model 1).adapted t
  · have h1 : Measurable[englishBrownianSpikeFiltration t] (brownianSourceVectorModel 1 1) :=
      ((brownian_source_vector_model 1).adapted 1).mono
        (englishBrownianSpikeFiltration.mono (le_of_not_gt ht)) le_rfl
    have hm : Measurable[englishBrownianSpikeFiltration t]
        (fun ω => (1:ℝ) + Real.exp (brownianSourceVectorModel 1 1 ω 0)) :=
      measurable_const.add (((measurable_pi_apply (0 : Fin 1)).comp h1).exp)
    have he : {ω | t = englishBrownianSpikeClock ω} =
        {ω | (t:ℝ) = 1 + Real.exp (brownianSourceVectorModel 1 1 ω 0)} := by
      ext ω
      exact Subtype.ext_iff
    have hset : MeasurableSet[englishBrownianSpikeFiltration t] {ω | t = englishBrownianSpikeClock ω} := by
      rw [he]
      exact measurableSet_eq_fun measurable_const hm
    exact ((brownian_source_vector_model 1).adapted t).add
      (Measurable.ite hset measurable_const measurable_const)

theorem englishBrownianSpiked_not_continuous (ω : EnglishBrownianSpikeSample) :
    ¬ Continuous (fun t => englishBrownianSpiked t ω) := by
  intro hc
  have hh := hc.sub (brownianSourceVectorModel_continuous 1 ω)
  have he : (fun t => englishBrownianSpiked t ω-brownianSourceVectorModel 1 t ω) =
      (fun t => englishBrownianSingleSpike (englishBrownianSpikeClock ω) t) := by
    funext t
    exact add_sub_cancel_left _ _
  change Continuous (fun t => englishBrownianSpiked t ω-brownianSourceVectorModel 1 t ω) at hh
  rw [he] at hh
  exact englishBrownianSingleSpike_not_continuous _ hh

end ProSto.Brownian
