import ProSto.Gaussian.HeatBorelConvolutionCore

/-! A derived uniform-in-time integrable Gaussian envelope on a positive
compact time neighborhood. The coefficient bound follows from continuity on
that concrete interval, not from an assumed domination contract. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Gaussian

def heatBorelTimeCoefficient (n : ℕ) (s : ℝ) : ℝ :=
  |(2*Real.pi*s)^(-(n:ℝ)/2)/(2*s^2)|+
    |(n:ℝ)*(2*Real.pi*s)^(-(n:ℝ)/2)/(2*s)|

theorem heatBorelTimeCoefficient_continuousAt (n : ℕ) (s : ℝ) (hs : 0<s) :
    ContinuousAt (heatBorelTimeCoefficient n) s := by
  have hbase : ContinuousAt (fun u : ℝ => 2*Real.pi*u) s := continuousAt_const.mul continuousAt_id
  have hp : ContinuousAt (fun u : ℝ => (2*Real.pi*u)^(-(n:ℝ)/2)) s :=
    hbase.rpow_const (Or.inl (show 2*Real.pi*s ≠ 0 by positivity))
  have h1 : ContinuousAt (fun u : ℝ => (2*Real.pi*u)^(-(n:ℝ)/2)/(2*u^2)) s :=
    hp.div (continuousAt_const.mul (continuousAt_id.pow 2)) (show 2*s^2 ≠ 0 by positivity)
  have h2 : ContinuousAt (fun u : ℝ => (n:ℝ)*(2*Real.pi*u)^(-(n:ℝ)/2)/(2*u)) s :=
    (continuousAt_const.mul hp).div (continuousAt_const.mul continuousAt_id) (show 2*s ≠ 0 by positivity)
  exact h1.abs.add h2.abs

theorem heatBorelTimeDerivative_local_bound (n : ℕ) (t : ℝ) (ht : 0<t) :
    ∃ C : ℝ, 0≤C ∧ ∀ s ∈ Icc (t/2) (2*t), ∀ z : HeatBorelSpace n,
      |heatBorelTimeDerivative s z| ≤ C*heatBorelGaussianEnvelope (1/(4*t)) z := by
  have hcont : ContinuousOn (heatBorelTimeCoefficient n) (Icc (t/2) (2*t)) := by
    intro s hs
    have hspos : 0<s := lt_of_lt_of_le (by linarith : 0<t/2) hs.1
    exact (heatBorelTimeCoefficient_continuousAt n s hspos).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (t/2) (2*t))).exists_bound_of_continuousOn hcont
  have hC0 : 0≤C := by
    have hh := hC t (show t∈Icc (t/2) (2*t) from ⟨by linarith,by linarith⟩)
    exact (norm_nonneg _).trans hh
  refine ⟨C,hC0,?_⟩
  intro s hs z
  have hspos : 0<s := lt_of_lt_of_le (by linarith : 0<t/2) hs.1
  have hc : heatBorelTimeCoefficient n s ≤ C :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC s hs)
  let A := (2*Real.pi*s)^(-(n:ℝ)/2)/(2*s^2)
  let B := (n:ℝ)*(2*Real.pi*s)^(-(n:ℝ)/2)/(2*s)
  have hcoef : |A*‖z‖^2-B| ≤ C*(1+‖z‖^2) := by
    have hab : |A|+|B| ≤ C := hc
    calc
      _ ≤ |A*‖z‖^2| + |B| := abs_sub _ _
      _ = |A| * ‖z‖^2+|B| := by rw [abs_mul,abs_of_nonneg (sq_nonneg ‖z‖)]
      _ ≤ (|A|+|B|)*(1+‖z‖^2) := by nlinarith [abs_nonneg A,abs_nonneg B,mul_nonneg (abs_nonneg B) (sq_nonneg ‖z‖)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hab (by positivity)
  have harg : -‖z‖^2/(2*s) ≤ -‖z‖^2/(4*t) := by
    apply (div_le_div_iff₀ (by positivity : 0<2*s) (by positivity : 0<4*t)).mpr
    nlinarith [mul_nonneg (sq_nonneg ‖z‖) (sub_nonneg.mpr hs.2)]
  have hexp := Real.exp_le_exp.mpr harg
  have he : heatBorelTimeDerivative s z =
      (A*‖z‖^2-B)*Real.exp (-‖z‖^2/(2*s)) := by
    unfold heatBorelTimeDerivative sourceHeatKernel A B
    ring
  rw [he,abs_mul,abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (C*(1+‖z‖^2))*Real.exp (-‖z‖^2/(4*t)) :=
      mul_le_mul hcoef hexp (Real.exp_pos _).le (mul_nonneg hC0 (by positivity))
    _ = _ := by
      unfold heatBorelGaussianEnvelope
      have hh : -‖z‖^2/(4*t) = -(1/(4*t))*‖z‖^2 := by ring
      rw [hh]
      ring
end ProSto.Gaussian
