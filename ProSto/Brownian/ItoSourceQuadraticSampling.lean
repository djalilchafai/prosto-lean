import ProSto.Brownian.ItoSourceQuadraticDomain
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Actual untruncated Brownian dyadic sampling in the time-times-probability
 input space. Its error is controlled by the primitive Gaussian increments. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin 1 → ℝ}

lemma itoSourceQuadratic_increment_square (hB : IsSourceFilteredBrownian 1 P F B)
    (s t : ℝ≥0) (hst : s ≤ t) :
    (∫⁻ ω, ENNReal.ofReal ((B t ω 0-B s ω 0)^2) ∂P) = ENNReal.ofReal ((t-s : ℝ≥0) : ℝ) := by
  rcases hst.eq_or_lt with he|he
  · subst t
    simp
  have hl : HasLaw (fun ω => B t ω 0-B s ω 0) (gaussianReal 0 (t-s)) P := by
    exact ((measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 (t-s)) (0 : Fin 1)).hasLaw).comp
      (hB.increment_law s t he)
  have hm : (∫ ω, B t ω 0-B s ω 0 ∂P)=0 := hl.integral_eq.trans integral_id_gaussianReal
  have hv : Var[(fun ω => B t ω 0-B s ω 0);P]=((t-s : ℝ≥0) : ℝ) := by
    rw [hl.variance_eq, variance_id_gaussianReal]
  have hs := variance_eq_sub hl.hasGaussianLaw.memLp_two
  rw [hm] at hs
  have hi : Integrable (fun ω => (B t ω 0-B s ω 0)^2) P := by
    convert hl.hasGaussianLaw.memLp_two.integrable_mul hl.hasGaussianLaw.memLp_two using 1
    funext ω
    simp [sq]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun ω => sq_nonneg _))]
  congr 1
  simpa only [Pi.pow_apply,zero_pow (by norm_num : (2 : ℕ) ≠ 0),sub_zero,hv] using hs.symm


def itoSourceQuadraticDyadic (hB : IsSourceFilteredBrownian 1 P F B)
    (T : ℝ≥0) (n : ℕ) : ItoSourceDyadicElement P F T where
  level := n
  coefficient := fun i ω => B (itoSourceDyadicGrid T n i) ω 0
  measurable := fun _i => itoSourceQuadratic_adapted hB _
  memLp := fun _i => itoSourceQuadratic_memLp hB _

lemma itoSourceQuadratic_sampling_error_lintegral (T : ℝ≥0) :
    Tendsto (fun n => ∫⁻ r in Ioc 0 (T : ℝ),
      ENNReal.ofReal (((Real.toNNReal r-itoSourceDyadicSampleTime T n r : ℝ≥0) : ℝ)))
      atTop (𝓝 0) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have ht := tendsto_lintegral_of_dominated_convergence
    (μ := (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ)))
    (F := fun n r => ENNReal.ofReal
      (((Real.toNNReal r-itoSourceDyadicSampleTime T n r : ℝ≥0) : ℝ)))
    (f := fun _ => 0) (fun _ => ENNReal.ofReal (T : ℝ))
    (fun n => ENNReal.measurable_ofReal.comp
      (measurable_coe_nnreal_real.comp (measurable_real_toNNReal.sub
        (itoSourceDyadicSampleTime_measurable T n)))) ?_ ?_ ?_
  · simpa using ht
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    apply ENNReal.ofReal_le_ofReal
    calc
      ((Real.toNNReal r-itoSourceDyadicSampleTime T n r : ℝ≥0) : ℝ)
          ≤ (Real.toNNReal r : ℝ) := by exact_mod_cast tsub_le_self
      _ ≤ (T : ℝ) := by rw [Real.coe_toNNReal r hr.1.le]; exact hr.2
  · simp [lintegral_const,Real.volume_Ioc, ENNReal.mul_ne_top]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have h := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => Real.toNNReal r) atTop (𝓝 (Real.toNNReal r))).sub (itoSourceDyadicSampleTime_tendsto T hr))
    have hz : Tendsto (fun n => (Real.toNNReal r-itoSourceDyadicSampleTime T n r : ℝ≥0))
        atTop (𝓝 0) := by simpa using h
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (NNReal.continuous_coe.continuousAt.tendsto.comp hz)
    simpa only [Function.comp_def,NNReal.coe_zero,ENNReal.ofReal_zero] using hh

lemma itoSourceQuadratic_norm_square_formula {A : Type*} [MeasurableSpace A]
    {μ : Measure A} (f : A → ℝ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ a, ENNReal.ofReal ((f a)^2) ∂μ)^((2 : ℝ)⁻¹) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hf]
  simp only [ENNReal.toReal_ofNat,one_div,ENNReal.rpow_two]
  congr 2
  funext a
  rw [Real.enorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _) 2,sq_abs]

lemma itoSourceQuadratic_sample_L2 (hB : IsSourceFilteredBrownian 1 P F B) (T : ℝ≥0) :
    Tendsto (fun n => eLpNorm (fun p : ℝ × Ω =>
      B (itoSourceDyadicSampleTime T n p.1) p.2 0-B (Real.toNNReal p.1) p.2 0) 2
        (itoSourceTimeProbability P T)) atTop (𝓝 0) := by
  have hm := itoSourceTimeProbability_aemeasurable P (fun t ω => B t ω 0)
    (fun t => (itoSourceQuadratic_adapted hB t).mono (F.le t) le_rfl)
    (itoSourceQuadratic_cadlag hB) T
  have hs (n : ℕ) := itoSource_random_dyadic_joint_measurable (fun t ω => B t ω 0)
    (fun t => (itoSourceQuadratic_adapted hB t).mono (F.le t) le_rfl) T n
  have he (n : ℕ) : eLpNorm (fun p : ℝ × Ω =>
      B (itoSourceDyadicSampleTime T n p.1) p.2 0-B (Real.toNNReal p.1) p.2 0) 2
        (itoSourceTimeProbability P T) =
      (∫⁻ r in Ioc 0 (T : ℝ), ENNReal.ofReal
        (((Real.toNNReal r-itoSourceDyadicSampleTime T n r : ℝ≥0) : ℝ)))^((2 : ℝ)⁻¹) := by
    have hd : AEMeasurable (fun p : ℝ × Ω =>
        B (itoSourceDyadicSampleTime T n p.1) p.2 0-B (Real.toNNReal p.1) p.2 0)
        (itoSourceTimeProbability P T) := by
      convert (hs n).aemeasurable.sub hm using 1
    rw [itoSourceQuadratic_norm_square_formula _ hd.aestronglyMeasurable]
    congr 1
    rw [show itoSourceTimeProbability P T =
      ((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))).prod P from rfl,
      lintegral_prod (fun p : ℝ × Ω => ENNReal.ofReal
        ((B (itoSourceDyadicSampleTime T n p.1) p.2 0-B (Real.toNNReal p.1) p.2 0)^2))
        (by convert ENNReal.measurable_ofReal.comp_aemeasurable (hd.pow_const 2) using 1 <;> rfl)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hh := itoSourceQuadratic_increment_square hB (itoSourceDyadicSampleTime T n r)
      (Real.toNNReal r) (itoSourceDyadicSampleTime_bounds T n hr)
    calc
      _ = ∫⁻ ω, ENNReal.ofReal ((B (Real.toNNReal r) ω 0-B (itoSourceDyadicSampleTime T n r) ω 0)^2) ∂P := by
        apply lintegral_congr
        intro ω
        congr 1
        ring
      _ = _ := hh
  have ht := (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹)).continuousAt.tendsto.comp
    (itoSourceQuadratic_sampling_error_lintegral T)
  simpa only [he,Function.comp_def,ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)] using ht

lemma itoSourceQuadratic_elementary_L2 (hB : IsSourceFilteredBrownian 1 P F B) (T : ℝ≥0) :
    Tendsto (fun n => eLpNorm (fun p : ℝ × Ω =>
      (itoSourceQuadraticDyadic hB T n).integrand p-B (Real.toNNReal p.1) p.2 0) 2
        (itoSourceTimeProbability P T)) atTop (𝓝 0) := by
  have he (n : ℕ) : eLpNorm (fun p : ℝ × Ω =>
      (itoSourceQuadraticDyadic hB T n).integrand p-B (Real.toNNReal p.1) p.2 0) 2
        (itoSourceTimeProbability P T) =
      eLpNorm (fun p : ℝ × Ω =>
        B (itoSourceDyadicSampleTime T n p.1) p.2 0-B (Real.toNNReal p.1) p.2 0) 2
        (itoSourceTimeProbability P T) := by
    apply eLpNorm_congr_ae
    filter_upwards [itoSourceDyadicElementary_ae_sample P (fun t ω => B t ω 0) T n] with p hp
    change itoSourceDyadicElementary (fun t ω => B t ω 0) T n p.1 p.2-_= _
    rw [hp]
  simpa only [he] using itoSourceQuadratic_sample_L2 hB T

end
end ProSto.Brownian
