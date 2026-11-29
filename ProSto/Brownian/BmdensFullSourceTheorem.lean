import ProSto.Brownian.BmdensJointDensitySource
import ProSto.Brownian.BmdensActualHittingDensity

/-! Both literal clauses of source bmdens, retaining the actual raw supremum,
actual first-hit time, every real level and the zero-level atomic boundary. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

theorem bmdens_full_source_theorem {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hcomplete : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    (∀ t : ℝ≥0, 0 < t → P.map (brownianSupremumEndpoint B t) =
      volume.withDensity (fun p => ENNReal.ofReal (brownianSupremumEndpointDensityReal t p))) ∧
    (∀ a : ℝ, P.map (brownianLevelHittingReal B a) = P.map (fun ω => a^2/(B 1 ω)^2)) ∧
    (∀ a : ℝ, a ≠ 0 → P.map (brownianLevelHittingReal B a) =
      volume.withDensity (brownianLevyDensity a)) := by
  exact ⟨bmdens_source_item_one P F hcomplete B hB hm,
    bmdens_source_item_two P F hcomplete B hB hm⟩
end ProSto.Brownian
