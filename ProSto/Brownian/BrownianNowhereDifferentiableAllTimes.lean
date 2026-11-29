import ProSto.Brownian.BrownianNowhereDifferentiableCommonEvent
import ProSto.Brownian.BrownianNowhereDifferentiablePointBound

/-! Simultaneous all-time failure of a finite right local Lipschitz bound.
The event is chosen before the time, even if that time depends on the path. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

 theorem brownianNowhere_no_right_lipschitz_all_times
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hi : HasIndepIncrements B P)
    (hl : ∀ s t : ℝ≥0, s≤t → HasLaw (fun ω => B t ω-B s ω) (gaussianReal 0 (t-s)) P) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0, ¬BrownianNowhereRightLipschitzAt (fun t => B t ω) s := by
  filter_upwards [brownianNowhere_common_grid_event P B hi hl] with ω hω
  intro s hs
  obtain ⟨C,δ,hδ,hb⟩ := hs
  obtain ⟨K,hK⟩ := exists_nat_gt (s : ℝ)
  exact hω K C (brownianNowhere_point_bound_forces_bad_grid B ω s K C δ
    (by exact_mod_cast hK.le) hδ hb)

end ProSto.Brownian
