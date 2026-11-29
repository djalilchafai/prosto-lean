import ProSto.Brownian.DonskerArbitraryFiniteDimensional
import ProSto.Brownian.EnglishTimeInversionInitialBoundary

/-! The English Donsker display observes only positive times. At the single
observation time one, the centered iid Gaussian walk converges to the
zero-start Brownian marginal and cannot converge to a Brownian motion
started at one. -/

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
noncomputable section

namespace ProSto.Brownian

theorem english_donsker_positive_observation_requires_correct_start :
    let P := preBrownianNormalProduct
    let X := fun n (ω : PreBrownianNormalSample) => ω n
    let S := fun n => donskerWalk X 1 n 1
    iIndepFun X P ∧ (∀ n, HasLaw (X n) (gaussianReal 0 1) P) ∧
    TendstoInDistribution S atTop (brownianSourceScalarModel 1) (fun _ => P) P ∧
    IsFrenchSourceBrownian 1 (brownianSourceVectorProbability 1) englishDeterministicNonzeroStart ∧
    (∀ᵐ ω ∂brownianSourceVectorProbability 1, englishDeterministicNonzeroStart 0 ω = 1) ∧
    ¬ TendstoInDistribution S atTop (fun ω => englishDeterministicNonzeroStart 1 ω 0)
      (fun _ => P) (brownianSourceVectorProbability 1) := by
  dsimp only
  let X := fun n (ω : PreBrownianNormalSample) => ω n
  have hX := preBrownianNormalProduct_law 0
  have hv : Var[X 0; preBrownianNormalProduct] = 1 := by
    rw [hX.variance_eq, variance_id_gaussianReal]
    rfl
  have hm : (∫ ω, X 0 ω ∂preBrownianNormalProduct) = 0 := by
    rw [hX.integral_eq, integral_id_gaussianReal]
  have h := donsker_arbitrary_finite_dimensional_limit preBrownianNormalProduct X
    measurable_pi_apply preBrownianNormalProduct_independent
    (fun n => (preBrownianNormalProduct_law n).identDistrib hX) hX.hasGaussianLaw.memLp_two
    hm (by rw [hv]; norm_num) preBrownianNormalProduct brownianSourceScalarModel
    brownianSourceScalarModel_isBrownian brownianSourceScalarModel_measurable (fun _ : Fin 1 => 1)
  rw [hv] at h
  have hlim : TendstoInDistribution (fun n => donskerWalk X 1 n 1) atTop
      (brownianSourceScalarModel 1) (fun _ => preBrownianNormalProduct) preBrownianNormalProduct :=
    h.continuous_comp (g := fun z : EuclideanSpace ℝ (Fin 1) => z 0) (by fun_prop)
  refine ⟨preBrownianNormalProduct_independent, preBrownianNormalProduct_law, hlim,
    englishDeterministicNonzeroStart_isFrench, englishDeterministicNonzeroStart_initial, ?_⟩
  intro hbad
  have same := tendstoInDistribution_unique _ hlim hbad
  have hid := IdentDistrib.mk hlim.aemeasurable_limit hbad.aemeasurable_limit same
  have e := hid.integral_eq
  have ez := brownianSourceScalarModel_time_one_law.integral_eq
  rw [integral_id_gaussianReal] at ez
  have en := englishNonzeroStartInverted_time_one_mean
  simp only [englishNonzeroStartInverted_one] at en
  linarith

end ProSto.Brownian
