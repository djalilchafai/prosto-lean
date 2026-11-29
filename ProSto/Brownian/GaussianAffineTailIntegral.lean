import Mathlib

/-! Analytic inner integral in the source bmdens(i) joint density.
Differentiate the actual Gaussian density along x↦2x-y and apply the
nonpositive-derivative improper FTC, deriving integrability as well. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def brownianJointGaussianKernel (t : ℝ≥0) (y x : ℝ) : ℝ :=
  2*(2*x-y)/(t : ℝ)*gaussianPDFReal 0 t (2*x-y)

lemma gaussianPDFReal_zero_hasDerivAt (t : ℝ≥0) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 t) (-x/(t : ℝ)*gaussianPDFReal 0 t x) x := by
  have hh := (((hasDerivAt_id x).pow 2).neg.div_const (2*(t : ℝ))).exp.const_mul
    (Real.sqrt (2*Real.pi*(t : ℝ)))⁻¹
  simp only [Pi.neg_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at hh
  convert hh using 1
  · ext z
    simp only [gaussianPDFReal, sub_zero]
  · simp only [gaussianPDFReal, sub_zero]
    field_simp

lemma gaussianPDFReal_zero_tendsto_atTop (t : ℝ≥0) (ht : 0 < t) :
    Tendsto (gaussianPDFReal 0 t) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ => x^2/(2*(t : ℝ))) atTop atTop :=
    Tendsto.atTop_div_const (by positivity) (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp hp
  have hh := (tendsto_const_nhds (x := (Real.sqrt (2*Real.pi*(t : ℝ)))⁻¹)).mul he
  change Tendsto (fun x : ℝ => (Real.sqrt (2*Real.pi*(t : ℝ)))⁻¹ *
    Real.exp (-(x-0)^2/(2*(t : ℝ)))) atTop (𝓝 0)
  simpa only [sub_zero, neg_div, mul_zero, Function.comp_def] using hh

lemma brownianJointGaussianKernel_deriv (t : ℝ≥0) (ht : 0 < t) (y x : ℝ) :
    HasDerivAt (fun z => gaussianPDFReal 0 t (2*z-y))
      (-brownianJointGaussianKernel t y x) x := by
  have hinner : HasDerivAt (fun z : ℝ => 2*z-y) 2 x := by
    convert ((hasDerivAt_id x).const_mul 2).sub_const y using 1 <;> simp
  have hh := (gaussianPDFReal_zero_hasDerivAt t ht (2*x-y)).comp x hinner
  convert hh using 1
  · rfl
  · unfold brownianJointGaussianKernel
    ring

lemma brownianJointGaussianKernel_nonneg (t : ℝ≥0) (y x : ℝ)
    (hx : 0 ≤ x) (hy : y ≤ x) : 0 ≤ brownianJointGaussianKernel t y x := by
  unfold brownianJointGaussianKernel
  have hr : 0 ≤ 2*x-y := by linarith
  exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hr) t.property)
    (gaussianPDFReal_nonneg _ _ _)

lemma brownianJointGaussianKernel_integrable_and_integral
    (t : ℝ≥0) (ht : 0 < t) (a y : ℝ) (ha : 0 ≤ a) (hy : y ≤ a) :
    IntegrableOn (brownianJointGaussianKernel t y) (Ioi a) ∧
      (∫ x in Ioi a, brownianJointGaussianKernel t y x) = gaussianPDFReal 0 t (2*a-y) := by
  have hderiv : ∀ x ∈ Ici a, HasDerivAt (fun z => gaussianPDFReal 0 t (2*z-y))
      (-brownianJointGaussianKernel t y x) x := fun x _ => brownianJointGaussianKernel_deriv t ht y x
  have hneg : ∀ x ∈ Ioi a, -brownianJointGaussianKernel t y x ≤ 0 := by
    intro x hx
    exact neg_nonpos.mpr (brownianJointGaussianKernel_nonneg t y x (ha.trans hx.le) (hy.trans hx.le))
  have haff : Tendsto (fun x : ℝ => 2*x-y) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-y)
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id)
  have hlim := (gaussianPDFReal_zero_tendsto_atTop t ht).comp haff
  have hi := integrableOn_Ioi_deriv_of_nonpos' hderiv hneg hlim
  have he := integral_Ioi_of_hasDerivAt_of_nonpos' hderiv hneg hlim
  refine ⟨?_, ?_⟩
  · convert hi.neg using 1
    ext x
    exact (neg_neg _).symm
  · rw [integral_neg] at he
    linarith

/-- Nonnegative form needed by Fubini for the genuine density measure. -/
theorem brownianJointGaussianKernel_lintegral
    (t : ℝ≥0) (ht : 0 < t) (a y : ℝ) (ha : 0 ≤ a) (hy : y ≤ a) :
    (∫⁻ x in Ici a, ENNReal.ofReal (brownianJointGaussianKernel t y x)) =
      ENNReal.ofReal (gaussianPDFReal 0 t (2*a-y)) := by
  have hh := brownianJointGaussianKernel_integrable_and_integral t ht a y ha hy
  have hn : ∀ᵐ x ∂volume.restrict (Ioi a), 0 ≤ brownianJointGaussianKernel t y x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact brownianJointGaussianKernel_nonneg t y x (ha.trans hx.le) (hy.trans hx.le)
  have he := ofReal_integral_eq_lintegral_ofReal hh.1 hn
  rw [hh.2] at he
  have hsets : (volume : Measure ℝ).restrict (Ici a) = volume.restrict (Ioi a) := by
    apply Measure.restrict_congr_set
    exact Ioi_ae_eq_Ici.symm
  rw [hsets]
  exact he.symm
end ProSto.Brownian
