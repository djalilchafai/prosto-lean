import ProSto.Gaussian.CochranIidSampleCorollary

/-! Exact null rejection probabilities for the statistical tests mentioned
in French lines 360–361. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Gaussian

/-- A Borel rejection region for the Student mean test or the chi-square
variance test has exactly its reference probability under the given Gaussian
null sample. The mean statistic uses no known value of the variance. -/
theorem source_gaussian_sample_test_probabilities {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    (m σ : ℝ) (hσ : 0 < σ) (X : Fin n → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hl : ∀ i, HasLaw (X i) (gaussianReal m (σ ^ 2).toNNReal) P)
    (A : Set ℝ) (hA : MeasurableSet A) :
    let Z := fun ω => WithLp.toLp 2 (fun i => X i ω)
    P {ω | cochranStudentStatistic hn m (Z ω) ∈ A} = cochranStudentLaw (n-1) A ∧
    P {ω | cochranScaledSampleVariance hn σ (Z ω) ∈ A} = chiSquareLaw (n-1) A := by
  let Z := fun ω => WithLp.toLp 2 (fun i => X i ω)
  have hZ : Measurable Z := (by fun_prop : Measurable (WithLp.toLp 2)).comp (measurable_pi_iff.mpr hm)
  have hm0 : Measurable (cochranEmpiricalMean n) := by unfold cochranEmpiricalMean; fun_prop
  have hv : Measurable (cochranSampleVariance hn) := by
    unfold cochranSampleVariance cochranSampleResidual cochranEmpiricalMean
    fun_prop
  have hT : Measurable (cochranStudentStatistic hn m) := by
    unfold cochranStudentStatistic cochranSampleStdDev
    fun_prop
  have hQ : Measurable (cochranScaledSampleVariance hn σ) := by
    unfold cochranScaledSampleVariance
    fun_prop
  obtain ⟨_,_,hq,ht⟩ := cochran_iidGaussian_sample_corollary hn m σ hσ P X hm hi hl
  exact ⟨(Measure.map_apply (hT.comp hZ) hA).symm.trans (congrArg (· A) ht),
    (Measure.map_apply (hQ.comp hZ) hA).symm.trans (congrArg (· A) hq)⟩

end ProSto.Gaussian
