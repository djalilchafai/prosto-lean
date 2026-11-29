import ProSto.Brownian.BmFourierLaplaceMgfUniqueness
import ProSto.Brownian.SourceFilteredBrownian
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Actual finite-dimensional Gaussian Fourier/Laplace test laws. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

instance sourceBrownianGaussian_probability (d : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (sourceBrownianGaussian d v) := by
  unfold sourceBrownianGaussian
  infer_instance

instance sourceBrownianGaussian_isGaussian (d : ℕ) (v : ℝ≥0) :
    IsGaussian (sourceBrownianGaussian d v) := by
  have hg : HasGaussianLaw (fun x : Fin d → ℝ => x) (sourceBrownianGaussian d v) :=
    (iIndepFun_pi (μ := fun _ : Fin d => gaussianReal 0 v)
      (X := fun _ : Fin d => id) (fun _ => aemeasurable_id)).hasGaussianLaw
      (fun i => (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 v) i).hasLaw.hasGaussianLaw)
  have hh := hg.isGaussian_map
  change IsGaussian ((sourceBrownianGaussian d v).map id) at hh
  simpa only [Measure.map_id] using hh

def sourceBrownianDot {d : ℕ} (freq x : Fin d → ℝ) : ℝ := ∑ i, freq i*x i
def sourceBrownianFrequencySquare {d : ℕ} (freq : Fin d → ℝ) : ℝ := ∑ i, (freq i)^2

theorem sourceBrownianFrequencySquare_nonneg {d : ℕ} (freq : Fin d → ℝ) :
    0 ≤ sourceBrownianFrequencySquare freq := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem sourceBrownianDot_scale {d : ℕ} (a : ℝ) (freq x : Fin d → ℝ) :
    sourceBrownianDot (fun i => a*freq i) x = a*sourceBrownianDot freq x := by
  simp only [sourceBrownianDot, Finset.mul_sum, mul_assoc]

theorem sourceBrownianFrequencySquare_scale {d : ℕ} (a : ℝ) (freq : Fin d → ℝ) :
    sourceBrownianFrequencySquare (fun i => a*freq i) = a^2*sourceBrownianFrequencySquare freq := by
  simp only [sourceBrownianFrequencySquare, mul_pow, Finset.mul_sum]

theorem sourceBrownianGaussian_dot_mgf {d : ℕ} (freq : Fin d → ℝ) (v : ℝ≥0) (u : ℝ) :
    mgf (sourceBrownianDot freq) (sourceBrownianGaussian d v) u =
      Real.exp ((v : ℝ)*sourceBrownianFrequencySquare freq*u^2/2) := by
  classical
  let μ := sourceBrownianGaussian d v
  let U := fun i (x : Fin d → ℝ) => freq i*x i
  have hi : iIndepFun U μ :=
    (iIndepFun_pi (μ := fun _ : Fin d => gaussianReal 0 v)
      (X := fun _ : Fin d => id) (fun _ => aemeasurable_id)).comp
      (fun i x => freq i*x) (fun _ => measurable_const.mul measurable_id)
  have hs : sourceBrownianDot freq = ∑ i, U i := by ext x; simp [sourceBrownianDot, U]
  rw [hs, hi.mgf_sum (fun i => measurable_const.mul (measurable_pi_apply i)) Finset.univ]
  have hm (i : Fin d) : mgf (U i) μ u = Real.exp ((v : ℝ)*(freq i*u)^2/2) := by
    change mgf (fun x : Fin d → ℝ => freq i*x i) μ u = _
    rw [mgf_const_mul]
    have hL : HasLaw (fun x : Fin d → ℝ => x i) (gaussianReal 0 v) μ :=
      (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 v) i).hasLaw
    simpa only [zero_mul, zero_add] using mgf_gaussianReal hL (freq i*u)
  simp_rw [hm]
  rw [← Real.exp_sum]
  congr 1
  change (∑ i : Fin d, (v : ℝ)*(freq i*u)^2/2) = (v : ℝ)*(∑ i : Fin d, (freq i)^2)*u^2/2
  calc
    _ = ∑ i : Fin d, ((v : ℝ)*u^2/2)*(freq i)^2 := Finset.sum_congr rfl (fun _ _ => by ring)
    _ = ((v : ℝ)*u^2/2)*(∑ i : Fin d, (freq i)^2) := (Finset.mul_sum ..).symm
    _ = _ := by ring

theorem sourceBrownianGaussian_dot_law {d : ℕ} (freq : Fin d → ℝ) (v : ℝ≥0) :
    HasLaw (sourceBrownianDot freq)
      (gaussianReal 0 ((v : ℝ)*sourceBrownianFrequencySquare freq).toNNReal)
      (sourceBrownianGaussian d v) := by
  have hv : 0 ≤ (v : ℝ)*sourceBrownianFrequencySquare freq :=
    mul_nonneg v.prop (sourceBrownianFrequencySquare_nonneg freq)
  have hDot : Measurable (sourceBrownianDot freq) := by
    unfold sourceBrownianDot
    fun_prop
  apply source_gaussian_law_of_mgf (sourceBrownianGaussian d v) (sourceBrownianDot freq)
    hDot.aemeasurable 0 ((v : ℝ)*sourceBrownianFrequencySquare freq).toNNReal
  intro u
  rw [sourceBrownianGaussian_dot_mgf]
  simp only [zero_mul, zero_add, Real.coe_toNNReal _ hv]

theorem sourceBrownianGaussian_dot_exp_integrable {d : ℕ} (freq : Fin d → ℝ) (v : ℝ≥0) :
    Integrable (fun x => Real.exp (sourceBrownianDot freq x)) (sourceBrownianGaussian d v) := by
  have h : 0 < mgf (sourceBrownianDot freq) (sourceBrownianGaussian d v) 1 := by
    rw [sourceBrownianGaussian_dot_mgf]
    exact Real.exp_pos _
  simpa only [one_mul] using mgf_pos_iff.mp h

theorem sourceBrownianGaussian_fourier_integral {d : ℕ} (freq : Fin d → ℝ) (v : ℝ≥0) :
    (∫ x, Complex.exp ((sourceBrownianDot freq x : ℂ)*Complex.I) ∂sourceBrownianGaussian d v) =
      Complex.exp (-(((v : ℝ)*sourceBrownianFrequencySquare freq/2 : ℝ) : ℂ)) := by
  let variance := ((v : ℝ)*sourceBrownianFrequencySquare freq).toNNReal
  have hL := sourceBrownianGaussian_dot_law freq v
  have he : (∫ x, Complex.exp ((sourceBrownianDot freq x : ℂ)*Complex.I)
      ∂sourceBrownianGaussian d v) = charFun (gaussianReal 0 variance) 1 := by
    symm
    rw [← hL.map_eq, charFun_apply_real, integral_map hL.aemeasurable (by fun_prop)]
    simp
  rw [he, charFun_gaussianReal]
  have hv : 0 ≤ (v : ℝ)*sourceBrownianFrequencySquare freq :=
    mul_nonneg v.prop (sourceBrownianFrequencySquare_nonneg freq)
  simp [variance, Real.coe_toNNReal _ hv]

theorem sourceBrownianGaussian_laplace_integral {d : ℕ} (freq : Fin d → ℝ) (v : ℝ≥0) :
    (∫ x, Real.exp (sourceBrownianDot freq x) ∂sourceBrownianGaussian d v) =
      Real.exp ((v : ℝ)*sourceBrownianFrequencySquare freq/2) := by
  simpa only [mgf, one_mul, one_pow, mul_one] using sourceBrownianGaussian_dot_mgf freq v 1

end ProSto.Brownian
