import ProSto.Brownian.EnglishBrownianConditionalHeatCompanion
import ProSto.Brownian.EnglishBrownianMarkovFrenchCompanion

/-! Uniform planar Brownian transition bounds into a ball, with the matching
leading coefficient from the origin. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def planarVisitBall (r : ℝ) := Metric.ball (0 : Fin 2 → ℝ) r

def planarVisitCoefficient (r : ℝ) : ℝ := volume.real (planarVisitBall r) / (2*Real.pi)

theorem planarVisitCoefficient_pos {r : ℝ} (hr : 0<r) : 0 < planarVisitCoefficient r :=
  div_pos (ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne'
    Metric.isBounded_ball.measure_lt_top.ne) (by positivity)

private theorem planar_heat_kernel (t : ℝ≥0) (z : Fin 2 → ℝ) :
    sourceWienerHeatKernel 2 t z = Real.exp (-(z 0^2+z 1^2)/(2*t)) / (2*Real.pi*t) := by
  simp only [sourceWienerHeatKernel, Fin.sum_univ_two, Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi*(t:ℝ))]

private theorem planar_heat_average_ball (r : ℝ) (x : Fin 2 → ℝ) (t : ℝ≥0) (ht : 0<t) :
    sourceBrownianHeatAverage t ((planarVisitBall r).indicator 1) x =
      ∫ z in planarVisitBall r, sourceWienerHeatKernel 2 t (x-z) := by
  rw [sourceBrownianHeatAverage_eq_convolution t ht,sourceBrownianHeatConvolution,
    ←integral_indicator (show MeasurableSet (planarVisitBall r) from measurableSet_ball)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ planarVisitBall r <;> simp [Set.indicator,hz]

private theorem planar_heat_upper {t : ℝ≥0} (ht : 0<t) (z : Fin 2 → ℝ) :
    sourceWienerHeatKernel 2 t z ≤ 1/(2*Real.pi*t) := by
  rw [planar_heat_kernel]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))

private theorem planar_heat_integrableOn_ball (r : ℝ) (x : Fin 2 → ℝ) {t : ℝ≥0} (ht : 0<t) :
    IntegrableOn (fun z => sourceWienerHeatKernel 2 t (x-z)) (planarVisitBall r) := by
  apply IntegrableOn.of_bound Metric.isBounded_ball.measure_lt_top (C := 1/(2*Real.pi*t))
  · simp_rw [planar_heat_kernel]
    fun_prop
  · exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sourceWienerHeatKernel_nonnegative _ _ _)]
      exact planar_heat_upper ht _

theorem planar_transition_ball_upper (r : ℝ) (x : Fin 2 → ℝ) {t : ℝ≥0} (ht : 0<t) :
    sourceBrownianHeatAverage t ((planarVisitBall r).indicator 1) x ≤ planarVisitCoefficient r/t := by
  rw [planar_heat_average_ball r x t ht]
  calc
    _ ≤ ∫ _ in planarVisitBall r, 1/(2*Real.pi*(t:ℝ)) := setIntegral_mono_on
      (planar_heat_integrableOn_ball r x ht) (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
      measurableSet_ball (fun z _ => planar_heat_upper ht _)
    _ = _ := by rw [setIntegral_const];simp only [planarVisitCoefficient,smul_eq_mul,div_eq_mul_inv,mul_inv_rev]; ring

theorem planar_zero_ball_lower {r : ℝ} (hr : 0<r) {t : ℝ≥0} (ht : 0<t) :
    Real.exp (-r^2/t)*planarVisitCoefficient r/t ≤
      sourceBrownianHeatAverage t ((planarVisitBall r).indicator 1) 0 := by
  rw [planar_heat_average_ball r 0 t ht]
  calc
    _ = ∫ _ in planarVisitBall r, Real.exp (-r^2/t)/(2*Real.pi*(t:ℝ)) := by
      rw [setIntegral_const];simp [planarVisitCoefficient,div_eq_mul_inv,smul_eq_mul];ring
    _ ≤ _ := by
      apply setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
        (planar_heat_integrableOn_ball r 0 ht) measurableSet_ball
      intro z hz
      have hz' : ‖z‖ < r := by simpa [planarVisitBall,Metric.mem_ball] using hz
      have hc (i : Fin 2) : |z i| < r := (norm_le_pi_norm z i).trans_lt hz'
      have h0 := abs_lt.mp (hc 0)
      have h1 := abs_lt.mp (hc 1)
      rw [planar_heat_kernel]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.mpr
      simp only [Pi.sub_apply,Pi.zero_apply,zero_sub,neg_sq]
      have hpos : (0:ℝ)<t := ht
      rw [div_le_div_iff₀ hpos (by positivity)]
      have hh : -(r^2)*2 ≤ -(z 0^2+z 1^2) := by nlinarith [sq_lt_sq' h0.1 h0.2,sq_lt_sq' h1.1 h1.2]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh hpos.le

end ProSto.Brownian
