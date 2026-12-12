import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral

/-! Integrable Gaussian envelopes on the actual finite-dimensional volume
space, including dimension0. These bounds supply the domination needed for
bounded-Borel heat-convolution differentiation, rather than assuming it. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Gaussian

abbrev HeatBorelSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

def heatBorelGaussianEnvelope {n : ℕ} (a : ℝ) (z : HeatBorelSpace n) : ℝ :=
  (1+‖z‖^2) * Real.exp (-a*‖z‖^2)

theorem heatBorelGaussian_integrable (n : ℕ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun z : HeatBorelSpace n => Real.exp (-a*‖z‖^2)) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have h : Integrable (fun z : Fin n → ℝ => ∏ i, Real.exp (-a*(z i)^2)) := by
    rw [volume_pi]
    exact Integrable.fintype_prod (f := fun _ x => Real.exp (-a*x^2)) (μ := fun _ => volume)
      (fun _ => integrable_exp_neg_mul_sq ha)
  convert h using 1
  funext z
  have hn : ‖WithLp.toLp 2 z‖^2 = ∑ i, (z i)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs,sq_abs]
  simp only [Function.comp_def,hn,← Real.exp_sum]
  congr 1
  simp [Finset.mul_sum]

theorem heatBorel_q_mul_exp_bound (a q : ℝ) (ha : 0 < a) (hq : 0 ≤ q) :
    q * Real.exp (-a*q) ≤ a⁻¹ := by
  have he : a*q ≤ Real.exp (a*q) := by linarith [Real.add_one_le_exp (a*q)]
  have hm := mul_le_mul_of_nonneg_right he (Real.exp_pos (-a*q)).le
  have hexp : Real.exp (a*q)*Real.exp (-a*q)=1 := by rw [← Real.exp_add]; simp
  rw [hexp] at hm
  rw [← one_div]
  apply (le_div_iff₀ ha).mpr
  nlinarith

theorem heatBorelGaussianEnvelope_bound {n : ℕ} (a : ℝ) (ha : 0 < a) (z : HeatBorelSpace n) :
    heatBorelGaussianEnvelope a z ≤ (1+(a/2)⁻¹)*Real.exp (-(a/2)*‖z‖^2) := by
  have hh := heatBorel_q_mul_exp_bound (a/2) (‖z‖^2) (by positivity) (sq_nonneg _)
  have he : Real.exp (-(a/2)*‖z‖^2) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
  have hf : Real.exp (-a*‖z‖^2) = Real.exp (-(a/2)*‖z‖^2)*Real.exp (-(a/2)*‖z‖^2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold heatBorelGaussianEnvelope
  rw [hf]
  calc
    _ = (Real.exp (-(a/2)*‖z‖^2)+‖z‖^2*Real.exp (-(a/2)*‖z‖^2))*Real.exp (-(a/2)*‖z‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add he hh) (Real.exp_pos _).le

theorem heatBorelGaussianEnvelope_nonnegative {n : ℕ} (a : ℝ) (z : HeatBorelSpace n) :
    0 ≤ heatBorelGaussianEnvelope a z := by unfold heatBorelGaussianEnvelope; positivity

theorem heatBorelGaussianEnvelope_integrable (n : ℕ) (a : ℝ) (ha : 0 < a) :
    Integrable (heatBorelGaussianEnvelope (n := n) a) := by
  apply ((heatBorelGaussian_integrable n (a/2) (by positivity)).const_mul (1+(a/2)⁻¹)).mono'
  · exact (by unfold heatBorelGaussianEnvelope; fun_prop : Continuous (heatBorelGaussianEnvelope (n := n) a)).aestronglyMeasurable
  · filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (heatBorelGaussianEnvelope_nonnegative a z)]
    exact heatBorelGaussianEnvelope_bound a ha z

end ProSto.Gaussian
