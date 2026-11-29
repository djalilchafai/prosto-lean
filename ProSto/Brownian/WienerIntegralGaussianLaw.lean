import ProSto.Brownian.WienerIntegralGaussianSpan
import ProSto.Brownian.PreBrownianHilbertGaussian

/-! Gaussianity of the actual completed Wiener integral follows from the
source's Gaussian L²-closure lemma applied to actual Brownian step sums.
Its mean and variance are then recovered from the completed isometry. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
open ProSto.Gaussian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)

def sourceWienerVariable (f : SourceWienerHilbert) : Ω → ℝ := sourceWienerIntegral P B hB f

theorem sourceWienerStepIntegralRaw_ae (a : SourceWienerStepCoefficients) :
    sourceWienerStepIntegralRaw P B hB a =ᵐ[P] fun ω => ∑ t ∈ a.support,a t * B t ω := by
  have hterm (t : a.support) :
      ((a t • sourceWienerBrownianLp P B hB t : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P] fun ω => a t*B t ω :=
    (Lp.coeFn_smul _ _).trans ((sourceWienerBrownianLp_ae P B hB t).fun_comp (fun x => a t*x))
  filter_upwards [Lp.coeFn_fun_finsetSum a.support (fun t => a t • sourceWienerBrownianLp P B hB t),
    ae_all_iff.mpr hterm] with ω hsum hω
  change (Finsupp.linearCombination ℝ (sourceWienerBrownianLp P B hB) a : Lp ℝ 2 P) ω = _
  rw [Finsupp.linearCombination_apply]
  exact hsum.trans (Finset.sum_congr rfl (fun t ht => hω ⟨t,ht⟩))

theorem sourceWienerStepIntegralRaw_gaussian (a : SourceWienerStepCoefficients) :
    HasGaussianLaw (sourceWienerStepIntegralRaw P B hB a) P := by
  have hg := (IsGaussianProcess.smul (fun t => a t) hB.toIsPreBrownianReal.isGaussianProcess).hasGaussianLaw_fun_sum (I := a.support)
  exact hg.congr (sourceWienerStepIntegralRaw_ae P B hB a).symm

theorem sourceWienerStepIntegralRaw_integral (a : SourceWienerStepCoefficients) :
    (∫ ω,sourceWienerStepIntegralRaw P B hB a ω ∂P) = 0 := by
  rw [integral_congr_ae (sourceWienerStepIntegralRaw_ae P B hB a),integral_finsetSum]
  · simp only [integral_const_mul,hB.toIsPreBrownianReal.integral_eval,mul_zero,Finset.sum_const_zero]
  · intro t ht
    exact hB.toIsPreBrownianReal.integrable_eval t |>.const_mul _

theorem sourceWienerVariable_gaussian (f : SourceWienerHilbert) : HasGaussianLaw (sourceWienerVariable P B hB f) P := by
  letI := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨a,ha⟩ := sourceWienerStep_approximation_exists f
  have hlim := sourceWienerIntegral_tendsto_of_step_approximation P B hB f a ha
  have he : Tendsto (fun n => eLpNorm ((sourceWienerStepIntegralRaw P B hB (a n) : Ω → ℝ)-
      sourceWienerVariable P B hB f) 2 P) atTop (𝓝 0) := by
    simpa only [sourceWienerVariable,Lp.edist_def] using tendsto_iff_edist_tendsto_0.mp hlim
  exact preBrownian_scalar_gaussian_L2_limit _ _
    (fun n => (Lp.stronglyMeasurable _).measurable) (Lp.stronglyMeasurable _).measurable
    (fun n => sourceWienerStepIntegralRaw_gaussian P B hB (a n)) (Lp.memLp _) he

theorem sourceWienerVariable_integral (f : SourceWienerHilbert) : (∫ ω,sourceWienerVariable P B hB f ω ∂P) = 0 := by
  letI := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨a,ha⟩ := sourceWienerStep_approximation_exists f
  have hlim := sourceWienerIntegral_tendsto_of_step_approximation P B hB f a ha
  have he : Tendsto (fun n => eLpNorm ((sourceWienerStepIntegralRaw P B hB (a n) : Ω → ℝ)-
      sourceWienerVariable P B hB f) 2 P) atTop (𝓝 0) := by
    simpa only [sourceWienerVariable,Lp.edist_def] using tendsto_iff_edist_tendsto_0.mp hlim
  have hm := gvec_integral_tendsto (fun n => (sourceWienerStepIntegralRaw P B hB (a n) : Ω → ℝ))
    (sourceWienerVariable P B hB f) (fun _ => Lp.memLp _) he
  simp only [sourceWienerStepIntegralRaw_integral P B hB] at hm
  exact tendsto_nhds_unique hm tendsto_const_nhds

theorem sourceWienerVariable_covariance (f g : SourceWienerHilbert) :
    covariance (sourceWienerVariable P B hB f) (sourceWienerVariable P B hB g) P = inner ℝ f g := by
  letI := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hf : MemLp (sourceWienerVariable P B hB f) 2 P := Lp.memLp _
  have hg : MemLp (sourceWienerVariable P B hB g) 2 P := Lp.memLp _
  rw [covariance_eq_sub hf hg,sourceWienerVariable_integral P B hB f,
    sourceWienerVariable_integral P B hB g,zero_mul,sub_zero]
  change (∫ ω,sourceWienerVariable P B hB f ω * sourceWienerVariable P B hB g ω ∂P) = _
  rw [gvec_integral_mul_eq_inner _ _ hf hg]
  simp only [sourceWienerVariable,Lp.toLp_coeFn]
  exact sourceWienerIntegral_inner P B hB f g

theorem sourceWienerVariable_law (f : SourceWienerHilbert) :
    HasLaw (sourceWienerVariable P B hB f) (gaussianReal 0 (‖f‖₊^2)) P := by
  have hg := sourceWienerVariable_gaussian P B hB f
  refine ⟨hg.aemeasurable,?_⟩
  rw [hg.map_eq_gaussianReal,sourceWienerVariable_integral P B hB f]
  congr 1
  rw [← covariance_self hg.aemeasurable,sourceWienerVariable_covariance P B hB,real_inner_self_eq_norm_sq]
  change ((‖f‖₊ : ℝ)^2).toNNReal = ‖f‖₊^2
  rw [← NNReal.coe_pow,Real.toNNReal_coe]

end ProSto.Brownian
