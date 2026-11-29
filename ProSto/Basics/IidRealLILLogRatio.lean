import Mathlib

/-! Elementary logarithmic ratios used by the finite-variance LIL clock
change. Positive asymptotic proportionality and divergence imply first-log
and iterated-log ratios tending to one; these are derived from `log(a/b)`.
-/

open Filter
open scoped Topology

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_atTop_of_ratio {ι : Type*} (l : Filter ι) (a b : ι → ℝ) (c : ℝ)
    (hc : 0 < c) (hb : Tendsto b l atTop) (hr : Tendsto (fun i => a i / b i) l (𝓝 c)) :
    Tendsto a l atTop := by
  have hh := hr.pos_mul_atTop hc hb
  apply hh.congr'
  filter_upwards [hb.eventually_gt_atTop 0] with i hi
  exact div_mul_cancel₀ _ hi.ne'

theorem iidRealLIL_log_ratio_of_ratio {ι : Type*} (l : Filter ι) (a b : ι → ℝ) (c : ℝ)
    (hc : 0 < c) (hb : Tendsto b l atTop) (hr : Tendsto (fun i => a i / b i) l (𝓝 c)) :
    Tendsto (fun i => Real.log (a i) / Real.log (b i)) l (𝓝 1) := by
  have ha := iidRealLIL_atTop_of_ratio l a b c hc hb hr
  have hlog := (Real.continuousAt_log hc.ne').tendsto.comp hr
  have hsmall := hlog.div_atTop (Real.tendsto_log_atTop.comp hb)
  have hh : Tendsto (fun i => 1 + Real.log (a i / b i) / Real.log (b i)) l (𝓝 1) := by
    simpa only [add_zero, Function.comp_def] using tendsto_const_nhds.add hsmall
  apply hh.congr'
  filter_upwards [ha.eventually_gt_atTop 0, hb.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp hb).eventually_gt_atTop 0] with i hai hbi hlogbi
  rw [Real.log_div hai.ne' hbi.ne']
  have hlogbne : Real.log (b i) ≠ 0 := hlogbi.ne'
  field_simp [hlogbne]
  ring

theorem iidRealLIL_log_log_ratio_of_ratio {ι : Type*} (l : Filter ι) (a b : ι → ℝ) (c : ℝ)
    (hc : 0 < c) (hb : Tendsto b l atTop) (hr : Tendsto (fun i => a i / b i) l (𝓝 c)) :
    Tendsto (fun i => Real.log (Real.log (a i)) / Real.log (Real.log (b i))) l (𝓝 1) := by
  exact iidRealLIL_log_ratio_of_ratio l (fun i => Real.log (a i)) (fun i => Real.log (b i)) 1
    (by norm_num) (Real.tendsto_log_atTop.comp hb) (iidRealLIL_log_ratio_of_ratio l a b c hc hb hr)

end ProSto.Basics
