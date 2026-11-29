import ProSto.Gaussian.CochranIidSampleVectorLaw
import ProSto.Gaussian.CochranSampleVariance

/-! The proof by projection onto the constant vectors and their orthogonal
complement in `ch-gaussiennes.tex`, lines 365–369. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The constant line and its orthogonal complement are complementary. Their
actual orthogonal projections give the mean vector and residual vector, and
the residual projection kills every constant population mean. -/
theorem sample_mean_residual_direct_sum {n : ℕ} (hn : 0 < n) (m : ℝ) :
    let E := cochranMeanSubspace n
    IsCompl E Eᗮ ∧ m • cochranOnesVector n ∈ E ∧
      Eᗮ.starProjection (m • cochranOnesVector n) = 0 ∧
      ∀ x, E.starProjection x = cochranEmpiricalMean n x • cochranOnesVector n ∧
        Eᗮ.starProjection x = x - cochranEmpiricalMean n x • cochranOnesVector n := by
  refine ⟨(cochranMeanSubspace n).isCompl_orthogonal, Submodule.mem_span_singleton.mpr ⟨m, rfl⟩,
    ?_, fun x => ⟨cochran_meanSubspace_starProjection_eq_empiricalMean hn x,
      cochran_residualSubspace_starProjection_eq_centered hn x⟩⟩
  rw [cochran_residualSubspace_starProjection_eq_centered hn,
    cochranEmpiricalMean_smul_ones hn, sub_self]

/-- On the original sample space, the centered observation norm and the norm
of the difference of the two residual projections agree pointwise. Their
common scaled value is the unbiased variance times (n−1)/σ² and has the
chi-square law with n−1 degrees of freedom. -/
theorem gaussian_sample_residual_projection_chi_square
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) (m σ : ℝ) (hσ : 0 < σ)
    (X : Fin n → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hI : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal m (σ ^ 2).toNNReal) P) :
    let Z := fun ω => WithLp.toLp 2 (fun i => X i ω)
    let proj := (cochranMeanSubspace n)ᗮ.starProjection
    let residual := fun ω => Z ω - cochranEmpiricalMean n (Z ω) • cochranOnesVector n
    let Q := fun ω => ‖proj (Z ω) - proj (m • cochranOnesVector n)‖ ^ 2 / σ ^ 2
    (∀ ω, ‖residual ω‖ ^ 2 / σ ^ 2 = Q ω ∧
      Q ω = ((n - 1 : ℝ) / σ ^ 2) * cochranSampleVariance hn (Z ω)) ∧
      HasLaw Q (chiSquareLaw (n - 1)) P := by
  let Z := fun ω => WithLp.toLp 2 (fun i => X i ω)
  let μ := multivariateGaussian (m • cochranOnesVector n) (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hz : Measurable Z := (show Measurable (WithLp.toLp 2) by fun_prop).comp
    (measurable_pi_iff.mpr hm)
  have hZ : HasLaw Z μ P := ⟨hz.aemeasurable, cochran_iidGaussian_sampleVector_law m σ hσ P X hm hI hX⟩
  have hnorm : HasLaw (fun x => ‖cochranSampleResidual x‖ ^ 2 / σ ^ 2)
      (chiSquareLaw (n - 1)) μ := by
    refine ⟨Measurable.aemeasurable ?_, (cochran_sample_projection_corollary hn m σ hσ).2.2.2⟩
    unfold cochranSampleResidual cochranEmpiricalMean
    fun_prop
  obtain ⟨_, _, hzproj, hproj⟩ := sample_mean_residual_direct_sum (by omega : 0 < n) m
  dsimp only
  simp only [hzproj, sub_zero, fun x => (hproj x).2]
  refine ⟨fun ω => ⟨trivial, ?_⟩, hnorm.comp hZ⟩
  change ‖cochranSampleResidual (Z ω)‖ ^ 2 / σ ^ 2 =
    ((n - 1 : ℝ) / σ ^ 2) * (‖cochranSampleResidual (Z ω)‖ ^ 2 / (n - 1 : ℝ))
  have hdf : (n - 1 : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp

end ProSto.Gaussian
