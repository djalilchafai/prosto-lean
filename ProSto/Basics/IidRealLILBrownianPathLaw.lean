import Mathlib.Probability.BrownianMotion.Basic

/-! Brownian finite laws transferred by an actual whole-path measure
identity. Used after deriving the stopped-path law from strong Markov.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_isBrownian_of_path_law {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (Q : Measure Ω')
    (B : ℝ≥0 → Ω → ℝ) (Y : Ω' → ℝ≥0 → ℝ) (hB : IsBrownianReal B P)
    (hmB : ∀ t, Measurable (B t)) (hmY : AEMeasurable Y Q)
    (hc : ∀ᵐ ω ∂Q, Continuous (Y ω))
    (hmap : Q.map Y = P.map (fun ω t => B t ω)) :
    IsBrownianReal (fun t ω => Y ω t) Q := by
  refine ⟨⟨?_⟩, hc⟩
  intro I
  let e : (ℝ≥0 → ℝ) → (I → ℝ) := fun f => I.restrict f
  have he : Measurable e := Measurable.of_eval fun _ => measurable_pi_apply _
  refine ⟨he.comp_aemeasurable hmY, ?_⟩
  change Q.map (e ∘ Y) = _
  rw [← AEMeasurable.map_map_of_aemeasurable he.aemeasurable hmY, hmap,
    Measure.map_map he (Measurable.of_eval hmB)]
  exact (hB.hasLaw I).map_eq

end ProSto.Basics
