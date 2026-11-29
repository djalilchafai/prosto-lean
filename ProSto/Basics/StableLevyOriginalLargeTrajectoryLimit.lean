import ProSto.Basics.StableLevyOriginalLargeLinearTrajectoryLimit

/-! Genuine original-space fixed-cutoff large-walk J1 weak convergence.
The actual floor-index compensation is restored by its derived uniform
error bound and the vanishing original bounded compensation mean. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_original_large_J1_distribution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε) (T : ℝ≥0) (hT : 0 < T) :
    letI := stableLevyLargeJumpInput_probability α p ε h.alpha_pos h.balance_nonneg h.balance_le_one hε
    TendstoInDistribution (fun n => stableLevyOriginalLargeJ1Trajectory X μ a ε n T) atTop
      (stableLevyLargeJumpJ1Trajectory α p ε T) (fun _ => P) (stableLevyLargeJumpInput α p ε) := by
  haveI := stableLevyLargeJumpInput_probability α p ε h.alpha_pos h.balance_nonneg h.balance_le_one hε
  apply stableLevy_distribution_coupled_metric_transfer _ _ _ _ _
    (stableLevy_original_large_linear_J1_distribution P X hm μ hi hl h a ha ε hε T hT)
    (fun n => stableLevyOriginalLargeLinearJ1Trajectory_measurable X hm μ a ε n T)
    (fun n => stableLevyOriginalLargeJ1Trajectory_measurable X hm μ a ε n T)
  intro r hr
  have hh := ((stableLevyOriginalLargeMean_tendsto_zero μ h a ha ε hε).abs)
  simp only [abs_zero] at hh
  have hsmall : ∀ᶠ n : ℕ in atTop,|stableLevyOriginalLargeMean μ a ε n| < r := by
    exact (tendsto_order.mp hh).2 r hr
  apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)).congr'
  filter_upwards [hsmall] with n hn
  symm
  have hevent : {ω | r < dist (stableLevyOriginalLargeLinearJ1Trajectory X μ a ε n T ω)
      (stableLevyOriginalLargeJ1Trajectory X μ a ε n T ω)} = (∅ : Set Ω) := by
    ext ω
    constructor
    · intro hω
      have hb := stableLevyOriginalLargeLinearJ1Trajectory_floor_error X μ a ε n T ω
      rw [dist_comm] at hb
      exact False.elim ((not_lt.mpr hb) (hn.trans hω))
    · exact False.elim
  rw [hevent,measure_empty]

end ProSto.Basics
