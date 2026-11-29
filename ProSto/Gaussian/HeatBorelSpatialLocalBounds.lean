import ProSto.Gaussian.HeatBorelKernelDerivatives

/-! Concrete local spatial Gaussian derivative envelopes. These are integrable
in the integration variable; no derivative domination premise is introduced. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Gaussian

theorem heatBorel_shift_norm_bounds {n : ℕ} (z v : HeatBorelSpace n) (r : ℝ)
    (hv : ‖v‖ ≤ 1) (hr : |r| ≤ 1) :
    ‖z+r•v‖^2 ≤ 2*‖z‖^2+2 ∧ ‖z‖^2 ≤ 2*‖z+r•v‖^2+2 ∧
      |inner ℝ (z+r•v) v| ≤ ‖z‖^2+2 ∧ (inner ℝ (z+r•v) v)^2 ≤ 2*‖z‖^2+2 := by
  have hb : ‖r•v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs]
    nlinarith [norm_nonneg v,abs_nonneg r]
  have h1 : ‖z+r•v‖ ≤ ‖z‖+1 := (norm_add_le _ _).trans (add_le_add le_rfl hb)
  have h2 : ‖z‖ ≤ ‖z+r•v‖+1 := by
    calc
      ‖z‖ = ‖(z+r•v)-r•v‖ := by congr 1; abel
      _ ≤ ‖z+r•v‖+‖r•v‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl hb
  have hsq1 : ‖z+r•v‖^2 ≤ (‖z‖+1)^2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq2 : ‖z‖^2 ≤ (‖z+r•v‖+1)^2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h3 : ‖z+r•v‖^2 ≤ 2*‖z‖^2+2 := by nlinarith [sq_nonneg (‖z‖-1)]
  have h4 : ‖z‖^2 ≤ 2*‖z+r•v‖^2+2 := by nlinarith [sq_nonneg (‖z+r•v‖-1)]
  have hi : |inner ℝ (z+r•v) v| ≤ ‖z+r•v‖ := by
    calc
      _ ≤ ‖z+r•v‖*‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z+r•v‖*1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ = _ := mul_one _
  have hisq : (inner ℝ (z+r•v) v)^2 ≤ ‖z+r•v‖^2 := by
    simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hi (n := 2))
  exact ⟨h3,h4,by nlinarith [sq_nonneg (‖z‖-1)],hisq.trans h3⟩

theorem heatBorel_shift_gaussian_bound {n : ℕ} (t : ℝ) (ht : 0<t)
    (z v : HeatBorelSpace n) (r : ℝ) (hv : ‖v‖ ≤ 1) (hr : |r| ≤ 1) :
    Real.exp (-‖z+r•v‖^2/(2*t)) ≤
      Real.exp (1/(2*t))*Real.exp (-‖z‖^2/(4*t)) := by
  have hs := (heatBorel_shift_norm_bounds z v r hv hr).2.1
  have hq : -‖z+r•v‖^2 ≤ 1-‖z‖^2/2 := by nlinarith
  have hd := div_le_div_of_nonneg_right hq (by positivity : 0 ≤ 2*t)
  have he : (1-‖z‖^2/2)/(2*t) = 1/(2*t)+(-‖z‖^2/(4*t)) := by ring
  rw [he] at hd
  have hh := Real.exp_le_exp.mpr hd
  rwa [Real.exp_add] at hh

def heatBorelSpatialBound (n : ℕ) (t : ℝ) : ℝ :=
  (2*Real.pi*t)^(-(n:ℝ)/2)*Real.exp (1/(2*t))

theorem heatBorelSpatialBound_nonnegative (n : ℕ) (t : ℝ) (ht : 0<t) : 0 ≤ heatBorelSpatialBound n t := by
  unfold heatBorelSpatialBound
  positivity

theorem heatBorelKernel_local_spatial_gaussian {n : ℕ} (t : ℝ) (ht : 0<t)
    (z v : HeatBorelSpace n) (r : ℝ) (hv : ‖v‖ ≤ 1) (hr : |r| ≤ 1) :
    |sourceHeatKernel n t (z+r•v)| ≤ heatBorelSpatialBound n t * Real.exp (-(1/(4*t))*‖z‖^2) := by
  have hg := heatBorel_shift_gaussian_bound t ht z v r hv hr
  have hp : 0 ≤ (2*Real.pi*t)^(-(n:ℝ)/2) := by positivity
  have hnn : 0 ≤ sourceHeatKernel n t (z+r•v) := by unfold sourceHeatKernel; positivity
  rw [abs_of_nonneg hnn]
  have h := mul_le_mul_of_nonneg_left hg hp
  convert h using 1
  · rfl
  · have he : -‖z‖^2/(4*t) = -(1/(4*t))*‖z‖^2 := by ring
    rw [he]
    unfold heatBorelSpatialBound
    ring

theorem heatBorelKernel_local_spatial_bound {n : ℕ} (t : ℝ) (ht : 0<t)
    (z v : HeatBorelSpace n) (r : ℝ) (hv : ‖v‖ ≤ 1) (hr : |r| ≤ 1) :
    |sourceHeatKernel n t (z+r•v)| ≤ heatBorelSpatialBound n t * heatBorelGaussianEnvelope (1/(4*t)) z := by
  apply (heatBorelKernel_local_spatial_gaussian t ht z v r hv hr).trans
  unfold heatBorelGaussianEnvelope
  apply mul_le_mul_of_nonneg_left _ (heatBorelSpatialBound_nonnegative n t ht)
  have hh : 1 ≤ 1+‖z‖^2 := by nlinarith [sq_nonneg ‖z‖]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(1/(4*t))*‖z‖^2)).le

theorem heatBorelSpatialDerivative_local_bound {n : ℕ} (t : ℝ) (ht : 0<t)
    (z v : HeatBorelSpace n) (r : ℝ) (hv : ‖v‖ ≤ 1) (hr : |r| ≤ 1) :
    |heatBorelSpatialDerivative t (z+r•v) v| ≤
      (heatBorelSpatialBound n t*(2/t))*heatBorelGaussianEnvelope (1/(4*t)) z := by
  have hi := (heatBorel_shift_norm_bounds z v r hv hr).2.2.1
  have hc : |-(inner ℝ (z+r•v) v)/t| ≤ (2/t)*(1+‖z‖^2) := by
    calc
      _ = |inner ℝ (z+r•v) v|/t := by rw [abs_div,abs_neg,abs_of_pos ht]
      _ ≤ (2*(1+‖z‖^2))/t := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖z‖]) ht.le
      _ = _ := by ring
  unfold heatBorelSpatialDerivative
  rw [abs_mul]
  calc
    _ ≤ ((2/t)*(1+‖z‖^2))*(heatBorelSpatialBound n t*Real.exp (-(1/(4*t))*‖z‖^2)) :=
      mul_le_mul hc (heatBorelKernel_local_spatial_gaussian t ht z v r hv hr) (abs_nonneg _) (by positivity)
    _ = _ := by unfold heatBorelGaussianEnvelope; ring

theorem heatBorelSpatialSecond_local_bound {n : ℕ} (t : ℝ) (ht : 0<t)
    (z v : HeatBorelSpace n) (r : ℝ) (hv : ‖v‖ ≤ 1) (hr : |r| ≤ 1) :
    |heatBorelSpatialSecond t (z+r•v) v| ≤
      (heatBorelSpatialBound n t*(2/t^2+1/t))*heatBorelGaussianEnvelope (1/(4*t)) z := by
  have hi := (heatBorel_shift_norm_bounds z v r hv hr).2.2.2
  have hv2 : ‖v‖^2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hc : |(inner ℝ (z+r•v) v)^2/t^2-‖v‖^2/t| ≤ (2/t^2+1/t)*(1+‖z‖^2) := by
    calc
      _ ≤ |(inner ℝ (z+r•v) v)^2/t^2|+|‖v‖^2/t| := abs_sub _ _
      _ = (inner ℝ (z+r•v) v)^2/t^2+‖v‖^2/t := by rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
      _ ≤ (2*‖z‖^2+2)/t^2+1/t :=
        add_le_add (div_le_div_of_nonneg_right hi (sq_nonneg _)) (div_le_div_of_nonneg_right hv2 ht.le)
      _ = (2/t^2+1/t)*(1+‖z‖^2)-‖z‖^2/t := by ring
      _ ≤ _ := sub_le_self _ (by positivity)
  unfold heatBorelSpatialSecond
  rw [abs_mul]
  calc
    _ ≤ ((2/t^2+1/t)*(1+‖z‖^2))*(heatBorelSpatialBound n t*Real.exp (-(1/(4*t))*‖z‖^2)) :=
      mul_le_mul hc (heatBorelKernel_local_spatial_gaussian t ht z v r hv hr) (abs_nonneg _) (by positivity)
    _ = _ := by unfold heatBorelGaussianEnvelope; ring

end ProSto.Gaussian
