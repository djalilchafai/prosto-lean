import ProSto.Gaussian.MarcinkiewiczGaussianDifferenceBound
import ProSto.Gaussian.MarcinkiewiczGaussianLocalModulus

/-! Actual positive Fourier-difference kernels. Their integrability is
derived from boundedness, without moment hypotheses on the measure.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

noncomputable section
namespace ProSto.Gaussian

def marcinkiewiczGaussianSymmetricSteps (h : ℝ) : ℕ → List ℝ
  | 0 => []
  | k+1 => h :: (-h) :: marcinkiewiczGaussianSymmetricSteps h k

@[simp] theorem marcinkiewiczGaussianSymmetricSteps_length (h : ℝ) (k : ℕ) :
    (marcinkiewiczGaussianSymmetricSteps h k).length = 2*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [marcinkiewiczGaussianSymmetricSteps, ih]; omega

@[simp] theorem marcinkiewiczGaussianSymmetricSteps_sum (h : ℝ) (k : ℕ) :
    ((marcinkiewiczGaussianSymmetricSteps h k).map abs).sum = 2*k*|h| := by
  induction k with
  | zero => simp [marcinkiewiczGaussianSymmetricSteps]
  | succ k ih => simp only [marcinkiewiczGaussianSymmetricSteps, List.map_cons,
      List.sum_cons, abs_neg, ih, Nat.cast_add, Nat.cast_one]; ring

@[simp] theorem marcinkiewiczGaussianSymmetricSteps_prod (h : ℝ) (k : ℕ) :
    ((marcinkiewiczGaussianSymmetricSteps h k).map abs).prod = |h|^(2*k) := by
  induction k with
  | zero => simp [marcinkiewiczGaussianSymmetricSteps]
  | succ k ih => simp only [marcinkiewiczGaussianSymmetricSteps, List.map_cons,
      List.prod_cons, abs_neg, ih, Nat.mul_add, Nat.mul_one, pow_add]; ring

def marcinkiewiczGaussianPositiveKernel (h x : ℝ) : ℝ := 2 - 2*Real.cos (h*x)

theorem marcinkiewiczGaussianPositiveKernel_nonneg (h x : ℝ) :
    0 ≤ marcinkiewiczGaussianPositiveKernel h x := by
  unfold marcinkiewiczGaussianPositiveKernel
  linarith [Real.cos_le_one (h*x)]

theorem marcinkiewiczGaussianPositiveKernel_le_four (h x : ℝ) :
    marcinkiewiczGaussianPositiveKernel h x ≤ 4 := by
  unfold marcinkiewiczGaussianPositiveKernel
  linarith [Real.neg_one_le_cos (h*x)]

theorem marcinkiewiczGaussianPositiveKernel_cos_identity (t h x : ℝ) :
    2*Real.cos (t*x) - Real.cos ((t+h)*x) - Real.cos ((t-h)*x) =
      Real.cos (t*x) * marcinkiewiczGaussianPositiveKernel h x := by
  rw [add_mul, sub_mul, Real.cos_add, Real.cos_sub]
  unfold marcinkiewiczGaussianPositiveKernel
  ring

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

theorem marcinkiewiczGaussianPositiveKernel_integrable (h t : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ Real.cos (t*x) * marcinkiewiczGaussianPositiveKernel h x ^ k) μ := by
  have hLp : MemLp (fun x : ℝ ↦ Real.cos (t*x) * marcinkiewiczGaussianPositiveKernel h x ^ k) 1 μ := by
    apply MemLp.of_bound (by unfold marcinkiewiczGaussianPositiveKernel; fun_prop) (4^k)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (pow_nonneg (marcinkiewiczGaussianPositiveKernel_nonneg h x) k)]
    calc
      _ ≤ 1 * marcinkiewiczGaussianPositiveKernel h x ^ k :=
        mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _)
          (pow_nonneg (marcinkiewiczGaussianPositiveKernel_nonneg h x) k)
      _ ≤ 4^k := by
        rw [one_mul]
        exact pow_le_pow_left₀ (marcinkiewiczGaussianPositiveKernel_nonneg h x)
          (marcinkiewiczGaussianPositiveKernel_le_four h x) k
  exact hLp.integrable (by norm_num)

theorem marcinkiewiczGaussian_cosine_integral (t : ℝ) :
    (∫ x, Real.cos (t*x) ∂μ) = (charFun μ t).re := by
  have he : Integrable (fun x : ℝ ↦ Complex.exp ((t*x : ℝ) * Complex.I)) μ := by
    have hl : MemLp (fun x : ℝ ↦ Complex.exp ((t*x : ℝ) * Complex.I)) 1 μ :=
      MemLp.of_bound (by fun_prop) 1 (Eventually.of_forall fun x ↦ by simp [Complex.norm_exp])
    exact hl.integrable (by norm_num)
  simpa only [charFun_apply_real, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re,
    RCLike.re_to_complex] using integral_re he

theorem marcinkiewiczGaussian_positive_difference_integral (h t : ℝ) (k : ℕ) :
    darmoisSkitovichIteratedDifference (marcinkiewiczGaussianSymmetricSteps h k)
      (fun t ↦ (charFun μ t).re) t =
      ∫ x, Real.cos (t*x) * marcinkiewiczGaussianPositiveKernel h x ^ k ∂μ := by
  induction k generalizing t with
  | zero => simpa [marcinkiewiczGaussianSymmetricSteps] using
      (marcinkiewiczGaussian_cosine_integral μ t).symm
  | succ k ih =>
    simp only [marcinkiewiczGaussianSymmetricSteps,
      darmoisSkitovichIteratedDifference_cons, darmoisSkitovichDifference]
    rw [show t+h+-h=t by ring, ih t, ih (t+h), ih (t+-h)]
    have h0 := marcinkiewiczGaussianPositiveKernel_integrable μ h t k
    have hp := marcinkiewiczGaussianPositiveKernel_integrable μ h (t+h) k
    have hm := marcinkiewiczGaussianPositiveKernel_integrable μ h (t+-h) k
    rw [← integral_sub h0 hp, ← integral_sub hm h0]
    have h0p : Integrable (fun x ↦
        Real.cos (t*x) * marcinkiewiczGaussianPositiveKernel h x ^ k -
        Real.cos ((t+h)*x) * marcinkiewiczGaussianPositiveKernel h x ^ k) μ := h0.sub hp
    have hmp : Integrable (fun x ↦
        Real.cos ((t+-h)*x) * marcinkiewiczGaussianPositiveKernel h x ^ k -
        Real.cos (t*x) * marcinkiewiczGaussianPositiveKernel h x ^ k) μ := hm.sub h0
    rw [← integral_sub h0p hmp]
    apply integral_congr_ae
    filter_upwards [] with x
    have htrig := marcinkiewiczGaussianPositiveKernel_cos_identity t h x
    rw [show t+-h=t-h by ring]
    rw [pow_succ]
    linear_combination (norm := ring_nf) (marcinkiewiczGaussianPositiveKernel h x ^ k) * htrig

end ProSto.Gaussian
