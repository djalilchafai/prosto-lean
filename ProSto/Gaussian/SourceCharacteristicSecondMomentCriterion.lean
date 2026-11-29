import ProSto.Gaussian.SourceCharacteristicGradientHessian
import ProSto.Gaussian.MarcinkiewiczGaussianMomentRecovery
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! A characteristic function twice differentiable at the origin forces finite
second moments, for arbitrary finite-dimensional probability laws. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section
namespace ProSto.Gaussian

/-- A derivative that vanishes and is differentiable at zero controls the
original function quadratically on the positive half-line near zero. -/
private theorem local_quadratic_of_derivative_zero (f D : ℝ → ℝ)
    (hd : ∀ᶠ x in 𝓝 0, HasDerivAt f (D x) x) (h2 : DifferentiableAt ℝ D 0)
    (hz : D 0 = 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 0,
      0 ≤ t → |f t - f 0| ≤ C * t ^ 2 := by
  obtain ⟨C,hC,hb⟩ := h2.isBigO_sub.exists_nonneg
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), HasDerivAt f (D x) x ∧ |D x| ≤ C * |x| := by
    filter_upwards [hd,hb.bound] with x hx hx'
    exact ⟨hx,by simpa [hz, Real.norm_eq_abs] using hx'⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨C,hC,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with t ht
  intro ht0
  have small (x : ℝ) (hx : x ∈ Icc 0 t) :
      HasDerivAt f (D x) x ∧ |D x| ≤ C*|x| := by
    apply hball
    simpa [Real.dist_eq,abs_of_nonneg hx.1] using hx.2.trans_lt (show t < r by
      simpa [Real.dist_eq,abs_of_nonneg ht0] using ht)
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (small x hx).1.hasDerivWithinAt) (C := C*t)
    (fun x hx => (by simpa [Real.norm_eq_abs,abs_of_nonneg hx.1] using
      ((small x (Ico_subset_Icc_self hx)).2.trans
        (mul_le_mul_of_nonneg_left (by simpa [abs_of_nonneg hx.1] using hx.2.le) hC))))
    t (right_mem_Icc.mpr ht0)
  simpa [Real.norm_eq_abs,pow_two,mul_assoc] using he

/-- Fatou applied to scaled sine squares converts the quadratic bound on
1 − Re φ into a genuine second moment without assuming integrability. -/
private theorem second_moment_of_real_char_grad (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (D : ℝ → ℝ) (hd : ∀ᶠ x in 𝓝 0, HasDerivAt (fun t => (charFun μ t).re) (D x) x)
    (h2 : DifferentiableAt ℝ D 0) : Integrable (fun x : ℝ => x^2) μ := by
  let f := fun t : ℝ => (charFun μ t).re
  have hf : IsLocalMax f 0 := Eventually.of_forall fun t => by
    simpa [f] using (Complex.re_le_norm (charFun μ t)).trans (norm_charFun_le_one t)
  have hz : D 0 = 0 := (hd.self_of_nhds.deriv).symm.trans hf.deriv_eq_zero
  obtain ⟨C,hC,hbound⟩ := local_quadratic_of_derivative_zero f D hd h2 hz
  let h : ℕ → ℝ := fun n => 2/((n:ℝ)+1)
  let A : ℕ → ℝ := fun n => ((n:ℝ)+1)^2/4
  have hlim : Tendsto h atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  apply marcinkiewiczGaussian_even_moment_of_eventual_sine_bounds μ 1 (ENNReal.ofReal (2*C)) ENNReal.ofReal_ne_top
  filter_upwards [hlim.eventually hbound] with n hn
  have hn' := hn (show 0 ≤ h n by dsimp [h]; positivity)
  have hk : Integrable (fun x => marcinkiewiczGaussianPositiveKernel (h n) x ^ 1) μ := by
    simpa only [zero_mul, Real.cos_zero,one_mul] using marcinkiewiczGaussianPositiveKernel_integrable μ (h n) 0 1
  have hsin : Integrable (fun x => marcinkiewiczGaussianSineApprox n x ^ (2*1)) μ := by
    simpa only [marcinkiewiczGaussian_sine_kernel_identity] using hk.const_mul (A n ^ 1)
  rw [← ofReal_integral_eq_lintegral_ofReal hsin (Eventually.of_forall fun x => by change 0 ≤ marcinkiewiczGaussianSineApprox n x ^ 2; positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [marcinkiewiczGaussian_sine_kernel_identity,pow_one,integral_const_mul]
  change A n * (∫ x, 2 - 2 * Real.cos (h n * x) ∂μ) ≤ 2*C
  have hcos : Integrable (fun x : ℝ => Real.cos (h n*x)) μ :=
    (integrable_const (1:ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => by simp [Real.abs_cos_le_one])
  rw [integral_sub (integrable_const _) (hcos.const_mul _),integral_const_mul,integral_const]
  have hc := marcinkiewiczGaussian_cosine_integral μ (h n)
  rw [hc]
  have hb : 1 - (charFun μ (h n)).re ≤ C*(h n)^2 := by
    calc
      _ = -((charFun μ (h n)).re - 1) := by ring
      _ ≤ _ := (neg_le_abs _).trans (by simpa [f] using hn')
  have hA : 0 ≤ A n := by dsimp [A]; positivity
  have hcancel : A n * (h n)^2 = 1 := by dsimp [A,h]; field_simp; ring
  simp only [probReal_univ,one_smul]
  calc
    _ = 2*(A n*(1-(charFun μ (h n)).re)) := by ring
    _ ≤ 2*(A n*(C*(h n)^2)) := by gcongr
    _ = 2*C := by linear_combination (2*C)*hcancel

/-- Restrict the characteristic function and its first Fréchet derivative
to a coordinate line before applying the scalar moment criterion. -/
private theorem coordinate_square_integrable {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure μ] (i : Fin n)
    (hd : ∀ᶠ z in 𝓝 0, DifferentiableAt ℝ (charFun μ) z)
    (h2 : DifferentiableAt ℝ (fderiv ℝ (charFun μ)) 0) :
    MemLp (fun z : EuclideanSpace ℝ (Fin n) => z i) 2 μ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ i
  let ν := μ.map (fun z : EuclideanSpace ℝ (Fin n) => z i)
  let D := fun t : ℝ => (fderiv ℝ (charFun μ) (t • b) b).re
  have he : (fun t => charFun ν t) = fun t : ℝ => charFun μ (t • b) := by
    funext t
    rw [charFun_apply_real,charFun_apply]
    unfold ν
    rw [integral_map (by fun_prop) (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [] with z
    simp [b,real_inner_smul_right,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_right,
      mul_comm]
  have hline (x : ℝ) : HasDerivAt (fun t : ℝ => t • b) b x := by
    simpa using (hasDerivAt_id x).smul_const b
  have hline0 : Tendsto (fun t : ℝ => t • b) (𝓝 0) (𝓝 0) := by
    simpa using (hline 0).continuousAt.tendsto
  have hD : ∀ᶠ t in 𝓝 0, HasDerivAt (fun s => (charFun ν s).re) (D t) t := by
    filter_upwards [hline0.eventually hd] with t ht
    have hc := ht.hasFDerivAt.comp_hasDerivAt t (hline t)
    rw [show (fun s => (charFun ν s).re) = fun s : ℝ => (charFun μ (s • b)).re by
      simpa only using congrArg (fun g : ℝ → ℂ => fun t => (g t).re) he]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
  have h2' : DifferentiableAt ℝ D 0 := by
    have hl : DifferentiableAt ℝ (fun t : ℝ => fderiv ℝ (charFun μ) (t • b)) 0 :=
      (show DifferentiableAt ℝ (fderiv ℝ (charFun μ)) ((0 : ℝ) • b) by simpa using h2).comp (f := fun t : ℝ => t • b) 0 (hline 0).differentiableAt
    exact Complex.reCLM.differentiableAt.comp _ (hl.clm_apply (differentiableAt_const b))
  have hm : MemLp id 2 ν := (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
    (second_moment_of_real_char_grad ν D hD h2')
  exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mp hm

/-- An arbitrary random vector is square integrable exactly when its
characteristic function is twice Fréchet differentiable at zero. The
first derivative is defined in a neighborhood and is differentiable at zero. -/
theorem source_characteristic_twice_differentiable_iff_second_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Ω → EuclideanSpace ℝ (Fin n)) (hX : AEMeasurable X P) :
    MemLp X 2 P ↔
    (∀ᶠ z in 𝓝 0, DifferentiableAt ℝ (charFun (P.map X)) z) ∧
      DifferentiableAt ℝ (fderiv ℝ (charFun (P.map X))) 0 := by
  constructor
  · intro hm
    have hc := (source_characteristic_mean_gradient_covariance_hessian P X hm).2.1
    exact ⟨Eventually.of_forall fun x => hc.differentiable (by norm_num) x,
      (hc.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) 0⟩
  · rintro ⟨hd,h2⟩
    have hcoord (i : Fin n) := coordinate_square_integrable (P.map X) i hd h2
    apply (memLp_map_measure_iff aestronglyMeasurable_id hX).mp
    exact source_vector_memLp_two_of_coordinate_memLp (P.map X) hcoord

end ProSto.Gaussian
