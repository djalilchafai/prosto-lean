import ProSto.Gaussian.CochranIidSampleVectorLaw
import ProSto.Gaussian.CochranStudentizedVariables

/-!
# Cochran's sample corollary from scalar iid observations

Source: `ch-gaussiennes.tex:344–369`. The scalar iid Gaussian assumptions
first give the isotropic vector law. The orthogonal mean/residual projection
proof then supplies independence, the two marginal laws, and the Student law.
All conclusions below concern the observations on their original probability
space; no vector-law or independence conclusion is assumed.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- All four conclusions of the Gaussian-sample corollary, starting from the
source's independent scalar observations with common Gaussian law. -/
theorem cochran_iidGaussian_sample_corollary
    {n : ℕ} (hn : 2 ≤ n) (m σ : ℝ) (hσ : 0 < σ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → ℝ)
    (hMeasurable : ∀ i, Measurable (X i))
    (hIndependent : iIndepFun X P)
    (hMarginal : ∀ i,
      HasLaw (X i) (gaussianReal m ((σ ^ 2 : ℝ).toNNReal)) P) :
    let sample := fun ω => WithLp.toLp 2 (fun i : Fin n => X i ω)
    IndepFun (fun ω => cochranEmpiricalMean n (sample ω))
        (fun ω => cochranSampleVariance hn (sample ω)) P ∧
      P.map (fun ω => cochranEmpiricalMean n (sample ω)) =
        gaussianReal m ((σ ^ 2 / n : ℝ).toNNReal) ∧
      P.map (fun ω => cochranScaledSampleVariance hn σ (sample ω)) =
        chiSquareLaw (n - 1) ∧
      P.map (fun ω => cochranStudentStatistic hn m (sample ω)) =
        cochranStudentLaw (n - 1) := by
  let sample := fun ω => WithLp.toLp 2 (fun i : Fin n => X i ω)
  let μ := multivariateGaussian (m • cochranOnesVector n)
    (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hs : Measurable sample := by
    exact (by fun_prop : Measurable (WithLp.toLp 2)).comp
      (measurable_pi_iff.mpr hMeasurable)
  have hLaw : P.map sample = μ :=
    cochran_iidGaussian_sampleVector_law m σ hσ P X hMeasurable hIndependent hMarginal
  have hm : Measurable (cochranEmpiricalMean n) := by
    unfold cochranEmpiricalMean
    fun_prop
  have hv : Measurable (cochranSampleVariance hn) := by
    unfold cochranSampleVariance cochranSampleResidual cochranEmpiricalMean
    fun_prop
  have hsc : Measurable (cochranScaledSampleVariance hn σ) := by
    unfold cochranScaledSampleVariance
    fun_prop
  have ht : Measurable (cochranStudentStatistic hn m) := by
    unfold cochranStudentStatistic cochranSampleStdDev
    fun_prop
  have hPair := (cochran_sampleMean_sampleVariance_independent hn m σ hσ).map_prod_eq_prod_map_map hm.aemeasurable hv.aemeasurable
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (indepFun_iff_map_prod_eq_prod_map_map
      (hm.comp hs).aemeasurable (hv.comp hs).aemeasurable).mpr
    calc
      P.map (fun ω => (cochranEmpiricalMean n (sample ω),
          cochranSampleVariance hn (sample ω))) =
          (P.map sample).map (fun x => (cochranEmpiricalMean n x,
            cochranSampleVariance hn x)) := (Measure.map_map (hm.prodMk hv) hs).symm
      _ = (μ.map (cochranEmpiricalMean n)).prod
          (μ.map (cochranSampleVariance hn)) := by rw [hLaw]; exact hPair
      _ = _ := by rw [← hLaw, Measure.map_map hm hs, Measure.map_map hv hs]
  · calc
      P.map (fun ω => cochranEmpiricalMean n (sample ω)) =
          (P.map sample).map (cochranEmpiricalMean n) := (Measure.map_map hm hs).symm
      _ = _ := by rw [hLaw]; exact cochran_empiricalMean_law hn m σ hσ
  · calc
      P.map (fun ω => cochranScaledSampleVariance hn σ (sample ω)) =
          (P.map sample).map (cochranScaledSampleVariance hn σ) :=
        (Measure.map_map hsc hs).symm
      _ = _ := by rw [hLaw]; exact cochran_scaledSampleVariance_law hn m σ hσ
  · calc
      P.map (fun ω => cochranStudentStatistic hn m (sample ω)) =
          (P.map sample).map (cochranStudentStatistic hn m) := (Measure.map_map ht hs).symm
      _ = _ := by rw [hLaw]; exact cochran_studentStatistic_law hn m σ hσ

end ProSto.Gaussian
