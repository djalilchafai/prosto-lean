import Mathlib

/-! Exact mean and ratio limits in ch-poisson.tex:1147–1153. These are
explicit numerical functions; the original-space expectation identity is
proved separately from actual laws and integrability. -/
open Filter Topology
noncomputable section
namespace ProSto.Poisson

def poissonBusMean (rate t : ℝ) : ℝ := (1-Real.exp (-rate*t))/rate+1/rate

theorem poissonBus_mean_strict (rate t : ℝ) (hr : 0 < rate) (ht : 0 < t) :
    1/rate < poissonBusMean rate t := by
  have he : Real.exp (-rate*t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hd : 0 < (1-Real.exp (-rate*t))/rate := div_pos (by linarith) hr
  unfold poissonBusMean
  linarith

theorem poissonBus_mean_ratio (rate t : ℝ) (hr : 0 < rate) :
    poissonBusMean rate t/(1/rate)=2-Real.exp (-rate*t) := by
  unfold poissonBusMean
  field_simp
  ring

theorem poissonBus_ratio_strictMono (rate : ℝ) (hr : 0 < rate) :
    StrictMono (fun t : ℝ => poissonBusMean rate t/(1/rate)) := by
  simp_rw [poissonBus_mean_ratio rate _ hr]
  intro s t hst
  have he : Real.exp (-rate*t) < Real.exp (-rate*s) := Real.exp_lt_exp.mpr (by nlinarith)
  linarith

theorem poissonBus_ratio_bounds (rate t : ℝ) (hr : 0 < rate) (ht : 0 ≤ t) :
    1 ≤ poissonBusMean rate t/(1/rate) ∧ poissonBusMean rate t/(1/rate) < 2 := by
  rw [poissonBus_mean_ratio rate t hr]
  have hle : Real.exp (-rate*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpos := Real.exp_pos (-rate*t)
  constructor <;> linarith

theorem poissonBus_exp_tail_atTop (rate : ℝ) (hr : 0 < rate) :
    Tendsto (fun t : ℝ => Real.exp (-rate*t)) atTop (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => rate*t) atTop atTop := tendsto_id.const_mul_atTop hr
  simpa only [Function.comp_def,neg_mul] using
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp)

theorem poissonBus_mean_atTop (rate : ℝ) (hr : 0 < rate) :
    Tendsto (poissonBusMean rate) atTop (𝓝 (2/rate)) := by
  have h := (((tendsto_const_nhds (x := (1:ℝ))).sub (poissonBus_exp_tail_atTop rate hr)).div_const rate).add
    (tendsto_const_nhds (x := (1:ℝ)/rate))
  change Tendsto (fun t : ℝ => (1-Real.exp (-rate*t))/rate+1/rate) atTop (𝓝 (2/rate))
  have he : ((1:ℝ)-0)/rate+1/rate=2/rate := by ring
  simpa only [he] using h

theorem poissonBus_ratio_atTop (rate : ℝ) (hr : 0 < rate) :
    Tendsto (fun t : ℝ => poissonBusMean rate t/(1/rate)) atTop (𝓝 2) := by
  simp_rw [poissonBus_mean_ratio rate _ hr]
  simpa using tendsto_const_nhds.sub (poissonBus_exp_tail_atTop rate hr)

theorem poissonBus_mean_at_zero (rate : ℝ) :
    Tendsto (poissonBusMean rate) (𝓝 0) (𝓝 (1/rate)) := by
  have hc : Continuous (poissonBusMean rate) := by unfold poissonBusMean; fun_prop
  simpa [poissonBusMean] using hc.tendsto 0

theorem poissonBus_ratio_at_zero (rate : ℝ) (hr : 0 < rate) :
    Tendsto (fun t : ℝ => poissonBusMean rate t/(1/rate)) (𝓝 0) (𝓝 1) := by
  simp_rw [poissonBus_mean_ratio rate _ hr]
  have hc : Continuous (fun t : ℝ => 2-Real.exp (-rate*t)) := by fun_prop
  convert hc.tendsto 0 using 1 <;> norm_num

end ProSto.Poisson
