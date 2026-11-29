import ProSto.Brownian.SourceGaussianRandomWalkGrid
import ProSto.Brownian.EnglishTimeInversionInitialBoundary

/-! At total time one with one grid point the simulation uses a single
standard normal. A deterministic nonzero initial value changes its law. -/

open MeasureTheory ProbabilityTheory
noncomputable section

namespace ProSto.Brownian

theorem source_simulation_one_point_nonzero_start :
    HasLaw (fun ω : PreBrownianNormalSample => ω 0) (gaussianReal 0 1) preBrownianNormalProduct ∧
    IsFrenchSourceBrownian 1 (brownianSourceVectorProbability 1) englishDeterministicNonzeroStart ∧
    (∀ᵐ ω ∂brownianSourceVectorProbability 1, englishDeterministicNonzeroStart 0 ω = 1) ∧
    ¬ IdentDistrib (fun ω : PreBrownianNormalSample => Real.sqrt ((1 : ℝ)/1) * ω 0)
      (fun ω => englishDeterministicNonzeroStart 1 ω 0)
      preBrownianNormalProduct (brownianSourceVectorProbability 1) := by
  refine ⟨preBrownianNormalProduct_law 0, englishDeterministicNonzeroStart_isFrench,
    englishDeterministicNonzeroStart_initial, ?_⟩
  simp only [div_one, Real.sqrt_one, one_mul]
  intro h
  have e := h.integral_eq
  rw [(preBrownianNormalProduct_law 0).integral_eq, integral_id_gaussianReal] at e
  have hmean := englishNonzeroStartInverted_time_one_mean
  simp only [englishNonzeroStartInverted_one] at hmean
  linarith

end ProSto.Brownian
