import ProSto.Basics.StableLevyMeasureTails
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Actual change of variables for jump densities under positive scaling.
This is used to derive the power-law Lévy measure homogeneity. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_map_withDensity_mul (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (c : ℝ) (hc : 0 < c) :
    (volume.withDensity f).map (fun x => c*x) =
      volume.withDensity (fun y => ENNReal.ofReal c⁻¹*f (y/c)) := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,withDensity_apply _ (hs.preimage (by fun_prop)),
    withDensity_apply _ hs]
  let H : ℝ → ℝ≥0∞ := s.indicator (fun y => f (y/c))
  have hH : Measurable H := (hf.comp (measurable_id.div_const c)).indicator hs
  have hm := lintegral_map hH (by fun_prop : Measurable (fun x : ℝ => c*x)) (μ := volume)
  rw [Real.map_volume_mul_left hc.ne',lintegral_smul_measure,smul_eq_mul,
    abs_of_pos (inv_pos.mpr hc)] at hm
  have he : (fun x : ℝ => H (c*x)) = ((fun x : ℝ => c*x) ⁻¹' s).indicator f := by
    funext x
    dsimp [H]
    by_cases hx : c*x ∈ s
    · have hx' : x ∈ (fun x : ℝ => c*x) ⁻¹' s := hx
      rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx']
      congr 1
      field_simp
    · have hx' : x ∉ (fun x : ℝ => c*x) ⁻¹' s := hx
      rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx']
  have hl : (∫⁻ x in (fun x : ℝ => c*x) ⁻¹' s, f x ∂volume) =
      ENNReal.ofReal c⁻¹*(∫⁻ y in s, f (y/c) ∂volume) := by
    rw [← lintegral_indicator (hs.preimage (by fun_prop)),← he]
    rw [← hm]
    change ENNReal.ofReal c⁻¹*(∫⁻ y, s.indicator (fun y => f (y/c)) y ∂volume) = _
    rw [lintegral_indicator hs]
  rw [hl,lintegral_const_mul (f := fun y : ℝ => f (y/c)) _
    (hf.comp (measurable_id.div_const c))]

end ProSto.Basics
