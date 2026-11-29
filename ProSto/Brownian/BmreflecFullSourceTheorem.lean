import ProSto.Brownian.BmreflecSupremumLaw

/-! Literal three-item bmreflec endpoint, with actual raw hitting/supremum
functions, and exactly the printed complete-filtration convention. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

/-- The three original reflection assertions, plus actual supremum
measurability, including t=0 and the boundary a=b=0. -/
theorem bmreflec_full_source_theorem {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hcomplete : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (t : ℝ≥0) :
    Measurable (pathSupremum (B := B) t) ∧
    (∀ a b : ℝ, 0 ≤ a → b ≤ a →
      (P {ω | brownianLevelHittingTime B a ω ≤ t ∧ B t ω-a ≤ -(a-b)} =
        P {ω | brownianLevelHittingTime B a ω ≤ t ∧ a-b ≤ B t ω-a}) ∧
      (P {ω | a ≤ pathSupremum (B := B) t ω ∧ B t ω ≤ b} =
        P {ω | 2*a-b ≤ B t ω})) ∧
    P.map (pathSupremum (B := B) t) = P.map (fun ω => |B t ω|) := by
  let : P.IsComplete := hcomplete.ambient_isComplete
  refine ⟨brownian_pathSupremum_measurable P B hm hB.cont t, ?_,
    bmreflec_supremum_abs_law P B hB hm t⟩
  intro a b ha hb
  exact ⟨bmreflec_source_hitting_symmetry P B hB hm a b t,
    bmreflec_supremum_reflection P B hB hm a ha b hb t⟩
end ProSto.Brownian
