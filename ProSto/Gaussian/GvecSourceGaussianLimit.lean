import ProSto.Gaussian.GvecSourceL2Parameters
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Source `gvec`: identify the actual L² limit by its characteristic function.
The exponential parameters converge by the preceding L² moment argument.
No packaged Gaussian-closure theorem, joint Gaussianity or limit-law premise is used. -/
open MeasureTheory ProbabilityTheory Filter Topology InnerProductSpace
open scoped ENNReal
noncomputable section
namespace ProSto.Gaussian
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The limit has an actual Gaussian law, through the printed characteristic-function proof. -/
theorem gvec_hasGaussianLaw_limit {d : ℕ}
    (F : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (f : Ω → EuclideanSpace ℝ (Fin d))
    (hF : ∀ n,Measurable (F n)) (hf : Measurable f) (hG : ∀ n,HasGaussianLaw (F n) P)
    (hf2 : MemLp f 2 P)
    (hconv : Tendsto (fun n => eLpNorm (F n-f) 2 P) atTop (𝓝 0)) : HasGaussianLaw f P := by
  have hF2 := fun n => (hG n).memLp_two
  have hprob := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hconv
  have hdist := hprob.tendstoInDistribution (fun n => (hF n).aemeasurable)
  apply (hasGaussianLaw_iff_charFun_map_eq hf.aemeasurable).mpr
  intro t
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := toDual ℝ _ t
  let Y (n : ℕ) (ω : Ω) := L (F n ω)
  let y (ω : Ω) := L (f ω)
  have hY : ∀ n,MemLp (Y n) 2 P := fun n => (hF2 n).continuousLinearMap_comp L
  have hy : MemLp y 2 P := hf2.continuousLinearMap_comp L
  have hYc := gvec_linear_L2_tendsto F f hF2 hf2 hconv L
  have hm := gvec_integral_tendsto Y y hY hYc
  have hv := gvec_covariance_tendsto Y Y y y hY hY hy hy hYc hYc
  have hvn (n : ℕ) : covariance (Y n) (Y n) P=Var[Y n; P] :=
    covariance_self (hY n).aestronglyMeasurable.aemeasurable
  simp only [hvn,covariance_self hy.aestronglyMeasurable.aemeasurable] at hv
  have hmC := Complex.continuous_ofReal.continuousAt.tendsto.comp hm
  have hvC := Complex.continuous_ofReal.continuousAt.tendsto.comp hv
  have he := (hmC.mul_const Complex.I).sub (hvC.div_const 2)
  have hexp := Complex.continuous_exp.continuousAt.tendsto.comp he
  have hchar := hdist.tendsto_charFun t
  have hform (n : ℕ) := (hG n).charFun_map_eq t
  have hs : Tendsto (fun n => charFun (P.map (F n)) t) atTop
      (𝓝 (Complex.exp ((∫ ω,inner ℝ t (f ω) ∂P : ℝ)*Complex.I-
        (Var[fun ω => inner ℝ t (f ω); P] : ℝ)/2))) := by
    simpa only [hform,Y,y,L,toDual_apply_apply,Function.comp_def] using hexp
  exact tendsto_nhds_unique hchar hs

/-- The actual Gaussian limit law has precisely the original vector mean and coordinate covariance. -/
theorem gvec_gaussian_actual_law {d : ℕ}
    (f : Ω → EuclideanSpace ℝ (Fin d)) (hf : Measurable f) (hG : HasGaussianLaw f P) :
    GaussianCharacteristicParameters (P.map f) (sourceGvecMean P f) (sourceGvecCov P f) ∧
      P.map f=multivariateGaussian (sourceGvecMean P f) (sourceGvecCov P f) := by
  letI := hG.isGaussian_map
  have hp := gaussianScalarTests_characteristic (gaussianScalarTests_of_isGaussian (P.map f))
  have hm : (∫ x,x ∂P.map f)=sourceGvecMean P f := by
    change (∫ x,id x ∂P.map f)=∫ ω,f ω ∂P
    exact integral_map hf.aemeasurable aestronglyMeasurable_id
  have hK : gaussianCovarianceMatrix (P.map f)=sourceGvecCov P f := by
    funext i j
    rw [gaussianCovarianceMatrix_entry]
    exact covariance_map (by fun_prop) (by fun_prop) hf.aemeasurable
  rw [hm,hK] at hp
  exact ⟨hp,gaussianCharacteristic_canonicalLaw hp⟩

end ProSto.Gaussian
