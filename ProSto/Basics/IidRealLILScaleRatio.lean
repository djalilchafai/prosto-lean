import ProSto.Basics.IidRealLILLogRatio

/-! The exact LIL normalizer and its clock-change ratio. The printed
normalizer uses `log(log n)`, with ordinary total real sqrt/division at the
irrelevant finite initial indices. All positivity is obtained eventually.
-/

open Filter
open scoped Topology

noncomputable section
namespace ProSto.Basics

def iidRealLILWalkScale (v : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2*v*(n : ℝ)*Real.log (Real.log (n : ℝ)))

def iidRealLILRealScale (t : ℝ) : ℝ := Real.sqrt (2*t*Real.log (Real.log t))

theorem iidRealLIL_scale_ratio_of_ratio {ι : Type*} (l : Filter ι) (a b : ι → ℝ) (c : ℝ)
    (hc : 0 < c) (hb : Tendsto b l atTop) (hr : Tendsto (fun i => a i / b i) l (𝓝 c)) :
    Tendsto (fun i => iidRealLILRealScale (a i) /
      Real.sqrt (2*c*b i*Real.log (Real.log (b i)))) l (𝓝 1) := by
  have ha := iidRealLIL_atTop_of_ratio l a b c hc hb hr
  have hll := iidRealLIL_log_log_ratio_of_ratio l a b c hc hb hr
  have hratio : Tendsto (fun i => a i / b i / c) l (𝓝 1) := by
    simpa only [div_self hc.ne'] using hr.div_const c
  have hp : Tendsto (fun i => (a i / b i / c) *
      (Real.log (Real.log (a i)) / Real.log (Real.log (b i)))) l (𝓝 1) := by
    simpa only [one_mul] using hratio.mul hll
  have hs : Tendsto (fun i => Real.sqrt ((a i / b i / c) *
      (Real.log (Real.log (a i)) / Real.log (Real.log (b i))))) l (𝓝 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using Real.continuous_sqrt.continuousAt.tendsto.comp hp
  apply hs.congr'
  filter_upwards [ha.eventually_gt_atTop 0, hb.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ha)).eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hb)).eventually_gt_atTop 0]
      with i hai hbi hllai hllbi
  dsimp only [Function.comp_def] at hllai hllbi
  have hnum : 0 ≤ 2*a i*Real.log (Real.log (a i)) := by positivity
  unfold iidRealLILRealScale
  rw [← Real.sqrt_div hnum]
  congr 1
  field_simp [hc.ne', hbi.ne', hllbi.ne']

theorem iidRealLILWalkScale_tendsto (v : ℝ) (hv : 0 < v) :
    Tendsto (iidRealLILWalkScale v) atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact Real.tendsto_sqrt_atTop.comp
    ((hn.const_mul_atTop (mul_pos (by norm_num : (0 : ℝ) < 2) hv)).atTop_mul_atTop₀
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hn)))

theorem iidRealLIL_sqrt_nat_div_walk_scale (v : ℝ) (hv : 0 < v) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) / iidRealLILWalkScale v n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hll := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hn)
  have hden : Tendsto (fun n : ℕ => Real.sqrt (2*v*Real.log (Real.log (n : ℝ)))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hll.const_mul_atTop (mul_pos (by norm_num : (0 : ℝ) < 2) hv))
  have hh : Tendsto (fun n : ℕ => 1 / Real.sqrt (2*v*Real.log (Real.log (n : ℝ)))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  apply hh.congr'
  filter_upwards [hn.eventually_gt_atTop 0, hll.eventually_gt_atTop 0] with n hnpos hllpos
  dsimp only [Function.comp_def] at hllpos
  have hfac : 0 ≤ 2*v*Real.log (Real.log (n : ℝ)) := by positivity
  have hscale : iidRealLILWalkScale v n = Real.sqrt (n : ℝ) *
      Real.sqrt (2*v*Real.log (Real.log (n : ℝ))) := by
    unfold iidRealLILWalkScale
    rw [show 2*v*(n : ℝ)*Real.log (Real.log (n : ℝ)) =
      (n : ℝ)*(2*v*Real.log (Real.log (n : ℝ))) by ring, Real.sqrt_mul hnpos.le]
  rw [hscale]
  field_simp [Real.sqrt_ne_zero'.mpr hnpos]

end ProSto.Basics
