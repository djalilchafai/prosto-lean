import ProSto.Brownian.BmhitActualStoppedExponential
import ProSto.Brownian.BmdensActualHittingDensity

/-! Literal bmhit: actual first-hit finiteness/measurability, displayed Laplace
transform and displayed density. The Laplace proof is the source optional
stopping/DCT proof. The density uses the source's expressly stated bmdens
reflection/inverse-chi-square alternative, rather than assuming an inversion
formula. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

theorem bmhit_full_source_theorem {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hcomplete : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a : ℝ) (ha : 0 < a) :
    Measurable (brownianLevelHittingTime B a) ∧
    Measurable (brownianLevelHittingReal B a) ∧
    (∀ᵐ ω ∂P, brownianLevelHittingTime B a ω < ∞ ∧
      B (brownianLevelHittingTime B a ω).toNNReal ω = a) ∧
    (∀ l : ℝ, 0 ≤ l →
      (∫ ω, Real.exp (-l * brownianLevelHittingReal B a ω) ∂P) =
        Real.exp (-a * Real.sqrt (2*l))) ∧
    P.map (brownianLevelHittingReal B a) = volume.withDensity (brownianLevyDensity a) := by
  let : P.IsComplete := hcomplete.ambient_isComplete
  refine ⟨brownian_level_hit_measurable_complete P B hm hB.cont a,
    brownian_level_hit_real_measurable P B hm hB.cont a, ?_, ?_,
    bmdens_actual_hitting_density P F hcomplete B hB hm a ha.ne'⟩
  · exact (brownianLevelHittingTime_finite_ae hB hm).mono fun ω hω => hω a
  · intro l hl
    exact bmhit_laplace_under_printed_convention P F hcomplete hB hm a ha l hl
end ProSto.Brownian
