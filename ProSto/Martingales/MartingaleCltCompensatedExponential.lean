import ProSto.Martingales.MartingaleCltConditionalCharacteristic

/-! Active `tlcmart`: the actual compensated exponential and its bounded
predictable factor. Factoring at the next conditional variance is algebraically
equivalent to the printed Y_(k-1) exp(a v_k) factor. -/
open MeasureTheory Filter
open scoped ENNReal Topology ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)

def martingaleCltCompensatedExponential (t : ℝ) (k : ℕ) (ω : Ω) : ℂ :=
  Complex.exp ((t*martingaleCltPrefix (fun j => X j ω) k : ℝ)*Complex.I -
    ((t^2/2*(1-martingaleCltPrefix
      (fun j => martingaleCltConditionalVariance P ℱ X j ω) k) : ℝ) : ℂ))

def martingaleCltPredictableExponential (t : ℝ) (k : ℕ) (ω : Ω) : ℂ :=
  Complex.exp ((t*martingaleCltPrefix (fun j => X j ω) k : ℝ)*Complex.I -
    ((t^2/2*(1-martingaleCltPrefix
      (fun j => martingaleCltConditionalVariance P ℱ X j ω) (k+1)) : ℝ) : ℂ))

theorem martingaleClt_prefix_measurable
    (hXs : ∀ j, StronglyMeasurable[ℱ (j+1)] (X j)) (k : ℕ) :
    Measurable[ℱ k] (fun ω => martingaleCltPrefix (fun j => X j ω) k) := by
  unfold martingaleCltPrefix
  apply Finset.measurable_sum
  intro j hj
  exact ((hXs j).mono (ℱ.mono (by have := Finset.mem_range.mp hj; omega))).measurable

theorem martingaleClt_variance_prefix_predictable (k : ℕ) :
    Measurable[ℱ k] (fun ω => martingaleCltPrefix
      (fun j => martingaleCltConditionalVariance P ℱ X j ω) (k+1)) := by
  unfold martingaleCltPrefix
  apply Finset.measurable_sum
  intro j hj
  exact (stronglyMeasurable_condExp.mono
    (ℱ.mono (by have := Finset.mem_range.mp hj; omega))).measurable

theorem martingaleCltPredictableExponential_measurable
    (hXs : ∀ j, StronglyMeasurable[ℱ (j+1)] (X j)) (t : ℝ) (k : ℕ) :
    Measurable[ℱ k] (martingaleCltPredictableExponential P ℱ X t k) := by
  have hs := martingaleClt_prefix_measurable ℱ X hXs k
  have hv := martingaleClt_variance_prefix_predictable P ℱ X k
  unfold martingaleCltPredictableExponential
  fun_prop

theorem martingaleCltCompensatedExponential_succ (t : ℝ) (k : ℕ) (ω : Ω) :
    martingaleCltCompensatedExponential P ℱ X t (k+1) ω =
      martingaleCltPredictableExponential P ℱ X t k ω * Complex.exp ((t*X k ω : ℝ)*Complex.I) := by
  rw [martingaleCltCompensatedExponential,martingaleCltPredictableExponential,← Complex.exp_add]
  congr 1
  simp only [martingaleCltPrefix,Finset.sum_range_succ,Complex.ofReal_add,Complex.ofReal_mul]
  ring

theorem martingaleCltCompensatedExponential_prev (t : ℝ) (k : ℕ) (ω : Ω) :
    martingaleCltCompensatedExponential P ℱ X t k ω =
      martingaleCltPredictableExponential P ℱ X t k ω *
        Complex.exp (-((t^2/2*martingaleCltConditionalVariance P ℱ X k ω : ℝ) : ℂ)) := by
  rw [martingaleCltCompensatedExponential,martingaleCltPredictableExponential,← Complex.exp_add]
  congr 1
  simp only [martingaleCltPrefix,Finset.sum_range_succ,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_one]
  push_cast
  ring

theorem martingaleCltPredictableExponential_norm (t : ℝ) (k : ℕ) (ω : Ω) :
    ‖martingaleCltPredictableExponential P ℱ X t k ω‖ =
      Real.exp (-(t^2/2)*(1-martingaleCltPrefix
        (fun j => martingaleCltConditionalVariance P ℱ X j ω) (k+1))) := by
  rw [martingaleCltPredictableExponential,Complex.norm_exp]
  rw [Complex.sub_re,Complex.ofReal_re]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_zero,zero_sub]
  congr 1
  ring

theorem martingaleCltCompensatedExponential_norm (t : ℝ) (k : ℕ) (ω : Ω) :
    ‖martingaleCltCompensatedExponential P ℱ X t k ω‖ =
      Real.exp (-(t^2/2)*(1-martingaleCltPrefix
        (fun j => martingaleCltConditionalVariance P ℱ X j ω) k)) := by
  rw [martingaleCltCompensatedExponential,Complex.norm_exp]
  rw [Complex.sub_re,Complex.ofReal_re]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_zero,zero_sub]
  congr 1
  ring

/-- All prefix bounds come from the actual terminal conditional variance. -/
theorem martingaleClt_variance_prefix_bounds (n : ℕ) (C : ℝ)
    (hV : ∀ᵐ ω ∂P, martingaleCltPrefix
      (fun j => martingaleCltConditionalVariance P ℱ X j ω) n ≤ C) :
    ∀ᵐ ω ∂P, ∀ k, k ≤ n → 0 ≤ martingaleCltPrefix
      (fun j => martingaleCltConditionalVariance P ℱ X j ω) k ∧
      martingaleCltPrefix (fun j => martingaleCltConditionalVariance P ℱ X j ω) k ≤ C := by
  have hn := ae_all_iff.mpr (martingaleCltConditionalVariance_nonneg P ℱ X)
  filter_upwards [hn,hV] with ω hnω hvω
  intro k hk
  exact ⟨Finset.sum_nonneg fun j _ => hnω j,
    (martingaleCltPrefix_monotone _ hnω hk).trans hvω⟩

theorem martingaleCltCompensatedExponential_measurable
    (hXs : ∀ j, StronglyMeasurable[ℱ (j+1)] (X j)) (t : ℝ) (k : ℕ) :
    Measurable[ℱ k] (martingaleCltCompensatedExponential P ℱ X t k) := by
  cases k with
  | zero =>
    have he : martingaleCltCompensatedExponential P ℱ X t 0 =
        fun _ => Complex.exp (-((t^2/2 : ℝ) : ℂ)) := by
      funext ω
      simp [martingaleCltCompensatedExponential,martingaleCltPrefix]
    rw [he]
    exact measurable_const
  | succ k =>
    have hp := (martingaleCltPredictableExponential_measurable P ℱ X hXs t k).mono
      (ℱ.mono (by omega : k ≤ k+1)) le_rfl
    have hx := (hXs k).measurable
    have he : martingaleCltCompensatedExponential P ℱ X t (k+1) = fun ω =>
        martingaleCltPredictableExponential P ℱ X t k ω * Complex.exp ((t*X k ω : ℝ)*Complex.I) :=
      funext (martingaleCltCompensatedExponential_succ P ℱ X t k)
    rw [he]
    fun_prop

theorem martingaleCltCompensatedExponential_norm_bound (n : ℕ) (C t : ℝ)
    (hV : ∀ᵐ ω ∂P, martingaleCltPrefix
      (fun j => martingaleCltConditionalVariance P ℱ X j ω) n ≤ C) (k : ℕ) (hk : k ≤ n) :
    ∀ᵐ ω ∂P, ‖martingaleCltCompensatedExponential P ℱ X t k ω‖ ≤ Real.exp ((t^2/2)*C) := by
  filter_upwards [martingaleClt_variance_prefix_bounds P ℱ X n C hV] with ω hω
  rw [martingaleCltCompensatedExponential_norm]
  apply Real.exp_le_exp.mpr
  have hb := (hω k hk).2
  have ha : 0 ≤ t^2/2 := by positivity
  nlinarith

theorem martingaleCltPredictableExponential_norm_bound (n : ℕ) (C t : ℝ)
    (hV : ∀ᵐ ω ∂P, martingaleCltPrefix
      (fun j => martingaleCltConditionalVariance P ℱ X j ω) n ≤ C) (k : ℕ) (hk : k < n) :
    ∀ᵐ ω ∂P, ‖martingaleCltPredictableExponential P ℱ X t k ω‖ ≤ Real.exp ((t^2/2)*C) := by
  filter_upwards [martingaleClt_variance_prefix_bounds P ℱ X n C hV] with ω hω
  rw [martingaleCltPredictableExponential_norm]
  apply Real.exp_le_exp.mpr
  have hb := (hω (k+1) (by omega)).2
  have ha : 0 ≤ t^2/2 := by positivity
  nlinarith

variable [IsProbabilityMeasure P]

theorem martingaleCltCompensatedExponential_integrable
    (hXs : ∀ j, StronglyMeasurable[ℱ (j+1)] (X j)) (n : ℕ) (C t : ℝ)
    (hV : ∀ᵐ ω ∂P, martingaleCltPrefix
      (fun j => martingaleCltConditionalVariance P ℱ X j ω) n ≤ C) (k : ℕ) (hk : k ≤ n) :
    Integrable (martingaleCltCompensatedExponential P ℱ X t k) P := by
  have hm := (martingaleCltCompensatedExponential_measurable P ℱ X hXs t k).mono (ℱ.le k) le_rfl
  exact memLp_one_iff_integrable.mp (MemLp.of_bound (p := (1 : ℝ≥0∞)) hm.aestronglyMeasurable
    (Real.exp ((t^2/2)*C)) (martingaleCltCompensatedExponential_norm_bound P ℱ X n C t hV k hk))

theorem martingaleClt_unit_exponential_integrable
    (hXm : ∀ j, Measurable (X j)) (t : ℝ) (k : ℕ) :
    Integrable (fun ω => Complex.exp ((t*X k ω : ℝ)*Complex.I)) P := by
  have hm : Measurable (fun ω => Complex.exp ((t*X k ω : ℝ)*Complex.I)) := by fun_prop
  apply memLp_one_iff_integrable.mp (MemLp.of_bound (p := (1 : ℝ≥0∞)) hm.aestronglyMeasurable 1 _)
  exact .of_forall fun ω => by rw [Complex.norm_exp]; simp

end ProSto.Martingales
