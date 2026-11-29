import ProSto.Gaussian.CochranIidSampleCorollary
import ProSto.Gaussian.CochranGammaInductionSource

/-! The finite-sum statistics of the iid Gaussian sample in
`ch-gaussiennes.tex`, lines 345–354. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The empirical mean and unbiased sample variance of the observations are
independent. The mean, scaled variance and Student statistic have the given
laws; the standard deviation in the denominator is strictly positive a.s. -/
theorem gaussian_sample_mean_variance_student
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 2 ≤ n) (m σ : ℝ) (hσ : 0 < σ)
    (X : Fin n → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hI : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal m (σ ^ 2).toNNReal) P) :
    let M := fun ω => (∑ i, X i ω) / n
    let V := fun ω => (∑ i, (X i ω - M ω) ^ 2) / (n - 1 : ℝ)
    IndepFun M V P ∧ HasLaw M (gaussianReal m (σ ^ 2 / n).toNNReal) P ∧
      HasLaw (fun ω => ((n - 1 : ℝ) / σ ^ 2) * V ω) (chiSquareLaw (n - 1)) P ∧
      (∀ᵐ ω ∂P, 0 < Real.sqrt (V ω)) ∧
      HasLaw (fun ω => Real.sqrt n * (M ω - m) / Real.sqrt (V ω))
        (cochranStudentLaw (n - 1)) P := by
  let M := fun ω => (∑ i, X i ω) / n
  let V := fun ω => (∑ i, (X i ω - M ω) ^ 2) / (n - 1 : ℝ)
  have hmM : Measurable M := by dsimp [M]; fun_prop
  have hmV : Measurable V := by dsimp [V]; fun_prop
  have hsample := cochran_iidGaussian_sample_corollary hn m σ hσ P X hm hI hX
  simp only [cochranStudentStatistic, cochranSampleStdDev, cochranScaledSampleVariance,
    cochranSampleVariance_eq_coordinate_sum, cochranEmpiricalMean] at hsample
  obtain ⟨hi, hmean, hscaled, ht⟩ := hsample
  have hsc : HasLaw (fun ω => ((n - 1 : ℝ) / σ ^ 2) * V ω) (chiSquareLaw (n - 1)) P := by
    refine ⟨Measurable.aemeasurable (by fun_prop), ?_⟩
    calc
      _ = P.map (fun ω => (n - 1 : ℝ) * V ω / σ ^ 2) := by
        congr 1
        funext ω
        ring
      _ = _ := hscaled
  have hdf : 0 < n - 1 := by omega
  have hac : chiSquareLaw (n - 1) ≪ volume := by
    rw [chiSquareLaw_eq_gammaMeasure _ hdf]
    exact withDensity_absolutelyContinuous _ _
  have hnz : ∀ᵐ ω ∂P, ((n - 1 : ℝ) / σ ^ 2) * V ω ≠ 0 :=
    (hsc.ae_iff (p := fun x : ℝ => x ≠ 0) (by fun_prop)).mpr (hac.ae_le (volume.ae_ne 0))
  refine ⟨hi, ⟨hmM.aemeasurable, hmean⟩, hsc, ?_, ⟨Measurable.aemeasurable (by fun_prop), ht⟩⟩
  filter_upwards [hnz] with ω hω
  change 0 < Real.sqrt (V ω)
  apply Real.sqrt_pos.2
  apply lt_of_le_of_ne
  · dsimp only [V]; exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
  · intro h
    exact hω (by rw [← h, mul_zero])

end ProSto.Gaussian
