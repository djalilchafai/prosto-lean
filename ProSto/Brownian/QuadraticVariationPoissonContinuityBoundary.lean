import ProSto.Brownian.QuadraticVariationPoissonModel
import ProSto.Poisson.InsuranceFortuneTrajectories

/-! Scope guard for D09: the genuine jump countermodel does not satisfy an
inherited continuous-path assumption. Thus it does not refute that distinct
reading of the English paragraph. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian
open ProSto.Poisson

theorem qvCompensatedPoisson_not_continuous (ω : SourcePoissonGoodClock) :
    ¬ Continuous (fun t => qvCompensatedPoisson t ω) := by
  intro hc
  have he : insuranceRuinFortune ω.val (fun _ => (-1:ℝ)) 0 (-1) =
      (fun t => qvCompensatedPoisson t ω) := by
    funext t
    simp [insuranceRuinFortune,qvCompensatedPoisson,qvPoissonCount]
    ring
  have hz := insuranceFortune_continuous_implies_zero_marks ω.val (fun _ => (-1:ℝ)) 0 (-1)
    ω.property.1 ω.property.2 (he.symm ▸ hc) 0
  norm_num at hz

theorem qvCompensatedPoisson_not_continuous_ae :
    ¬ (∀ᵐ ω ∂qvPoissonProbability,Continuous (fun t => qvCompensatedPoisson t ω)) := by
  intro h
  obtain ⟨ω,hω⟩ := h.exists
  exact qvCompensatedPoisson_not_continuous ω hω

end ProSto.Brownian
