import ProSto.Martingales.ContinuousLocalPhysicalDyadicGrid

/-! Actual containing cells of physical dyadic grids. All bounds are
physical-time statements, including zero and exact grid endpoints. -/
open MeasureTheory Set Filter
open scoped NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_physicalDyadicCell (n : ℕ) (s : ℝ≥0) : ℕ :=
  Nat.floor ((s : ℝ)*(2 : ℝ)^n)

lemma continuousLocal_physicalDyadicCell_bounds (n : ℕ) (s : ℝ≥0) :
    continuousLocal_physicalDyadicTime n (continuousLocal_physicalDyadicCell n s) ≤ s ∧
    s < continuousLocal_physicalDyadicTime n (continuousLocal_physicalDyadicCell n s+1) := by
  have hp : (0 : ℝ) < (2 : ℝ)^n := by positivity
  have hlo := Nat.floor_le (show 0 ≤ (s : ℝ)*(2 : ℝ)^n from by positivity)
  have hup := Nat.lt_floor_add_one ((s : ℝ)*(2 : ℝ)^n)
  constructor
  · change ((continuousLocal_physicalDyadicCell n s : ℕ) : ℝ≥0)/(2 : ℝ≥0)^n ≤ s
    rw [div_le_iff₀ (by positivity)]
    unfold continuousLocal_physicalDyadicCell
    exact_mod_cast hlo
  · change s < ((continuousLocal_physicalDyadicCell n s+1 : ℕ) : ℝ≥0)/(2 : ℝ≥0)^n
    rw [lt_div_iff₀ (by positivity)]
    unfold continuousLocal_physicalDyadicCell
    exact_mod_cast hup

lemma continuousLocal_physicalDyadicCell_before_horizon (n T : ℕ) (s : ℝ≥0)
    (hs : s < (T : ℝ≥0)) : continuousLocal_physicalDyadicCell n s < T*(2 : ℕ)^n := by
  unfold continuousLocal_physicalDyadicCell
  apply (Nat.floor_lt (by positivity : 0 ≤ (s : ℝ)*(2 : ℝ)^n)).2
  have hh : (s : ℝ)<(T : ℝ) := hs
  exact_mod_cast mul_lt_mul_of_pos_right hh (by positivity : (0 : ℝ)<(2 : ℝ)^n)

lemma continuousLocal_physicalDyadicCell_gap (n : ℕ) (s : ℝ≥0) :
    0 ≤ (s : ℝ)-(continuousLocal_physicalDyadicTime n (continuousLocal_physicalDyadicCell n s) : ℝ) ∧
    (s : ℝ)-(continuousLocal_physicalDyadicTime n (continuousLocal_physicalDyadicCell n s) : ℝ)<1/(2 : ℝ)^n := by
  have hh := continuousLocal_physicalDyadicCell_bounds n s
  have hlo : (continuousLocal_physicalDyadicTime n (continuousLocal_physicalDyadicCell n s) : ℝ) ≤ (s : ℝ) := hh.1
  have hup : (s : ℝ)<(continuousLocal_physicalDyadicTime n (continuousLocal_physicalDyadicCell n s+1) : ℝ) := hh.2
  refine ⟨sub_nonneg.mpr hlo,?_⟩
  unfold continuousLocal_physicalDyadicTime at *
  push_cast at *
  have hp : (0 : ℝ) < (2 : ℝ)^n := by positivity
  have he : ((continuousLocal_physicalDyadicCell n s : ℝ)+1)/(2 : ℝ)^n=
      (continuousLocal_physicalDyadicCell n s : ℝ)/(2 : ℝ)^n+1/(2 : ℝ)^n := by ring
  rw [he] at hup
  linarith

lemma continuousLocal_physicalDyadicCell_left_tendsto (s : ℝ≥0) :
    Tendsto (fun n => continuousLocal_physicalDyadicTime n (continuousLocal_physicalDyadicCell n s))
      atTop (𝓝 s) := by
  apply NNReal.tendsto_coe.1
  have hp : Tendsto (fun n : ℕ => 1/(2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [one_div_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1 : ℝ)/2 < 1)
  have hgap : Tendsto (fun n => (s : ℝ)-
      (continuousLocal_physicalDyadicTime n (continuousLocal_physicalDyadicCell n s) : ℝ))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp
      (fun n => (continuousLocal_physicalDyadicCell_gap n s).1)
      (fun n => (continuousLocal_physicalDyadicCell_gap n s).2.le)
  have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (s : ℝ)) atTop (𝓝 (s : ℝ))).sub hgap
  simpa only [sub_sub_cancel,sub_zero] using hh

end
end ProSto.Martingales
