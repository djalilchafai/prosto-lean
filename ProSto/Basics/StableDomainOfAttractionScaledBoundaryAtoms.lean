import ProSto.Basics.StableDomainOfAttractionRescaledJumpMeasures
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Atoms of the actual rescaled original laws disappear away from zero.
This is derived from regular variation; the original law may have atoms. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_absolute_boundary_mass_le (ν : Measure ℝ) [IsFiniteMeasure ν]
    (r s : ℝ) (hsr : s < r) :
    ν.real {x : ℝ | |x| = r} ≤
      ν.real {x : ℝ | s < |x|}-ν.real {x : ℝ | r < |x|} := by
  have hsub : {x : ℝ | r < |x|} ⊆ {x : ℝ | s < |x|} := by
    intro x hx
    exact hsr.trans hx
  rw [← measureReal_sdiff hsub (by measurability)]
  apply measureReal_mono (μ := ν) ?_ (measure_ne_top _ _)
  intro x hx
  change |x| = r at hx
  change s < |x| ∧ ¬r < |x|
  rw [hx]
  exact ⟨hsr,lt_irrefl r⟩

theorem stableDomain_scaled_boundary_atoms_vanish (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n => (stableDomainScaledJumpMeasure μ a n).real {x : ℝ | |x| = r})
      atTop (𝓝 0) := by
  let s : ℕ → ℝ := fun m => r*(1-1/((m : ℝ)+2))
  have hs (m : ℕ) : 0 < s m ∧ s m < r := by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hd : 0 < (m : ℝ)+2 := by linarith
    have hq : 0 < 1/((m : ℝ)+2) := by positivity
    have hq1 : 1/((m : ℝ)+2) < 1 := (div_lt_one hd).mpr (by linarith)
    dsimp [s]
    constructor <;> nlinarith
  have hfrac : Tendsto (fun m : ℕ => 1/((m : ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hsconv : Tendsto s atTop (𝓝 r) := by
    simpa only [s,sub_zero,mul_one] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hfrac).const_mul r
  have hdiff : Tendsto (fun m => (s m)^(-α)-r^(-α)) atTop (𝓝 0) := by
    have hh := ((Real.continuousAt_rpow_const r (-α) (Or.inl hr.ne')).tendsto.comp
      hsconv).sub_const (r^(-α))
    simpa only [Function.comp_def,sub_self] using hh
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨m,hm⟩ := (hdiff.eventually (eventually_lt_nhds hη)).exists
  have hupper := (stableDomain_scaled_tail_limit μ h a ha (s m) (hs m).1).sub
    (stableDomain_scaled_tail_limit μ h a ha r hr)
  filter_upwards [hupper.eventually (eventually_lt_nhds hm)] with n hn
  have hb := stableDomain_absolute_boundary_mass_le (stableDomainScaledJumpMeasure μ a n)
    r (s m) (hs m).2
  rw [stableDomain_scaled_absolute_mass μ a n (ha.positive n),
    stableDomain_scaled_absolute_mass μ a n (ha.positive n)] at hb
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  exact hb.trans_lt hn

theorem stableDomain_scaled_singleton_vanish (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (x : ℝ) (hx : x ≠ 0) :
    Tendsto (fun n => (stableDomainScaledJumpMeasure μ a n).real {x}) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_)
    (stableDomain_scaled_boundary_atoms_vanish μ h a ha |x| (abs_pos.mpr hx))
  apply measureReal_mono (μ := stableDomainScaledJumpMeasure μ a n) ?_ (measure_ne_top _ _)
  intro y hy
  simp only [mem_singleton_iff] at hy
  simp [hy]

end ProSto.Basics
