import ProSto.Brownian.BmdensInverseSquareLaw
import ProSto.Brownian.GaussianInverseSquareDensity

/-! Full law-and-density clause bmdens(ii) for all real levels. This does not
claim the separate joint maximum/endpoint density in bmdens(i). -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian

/-- Density of the actual first hit, with precisely the printed convention. -/
theorem bmdens_actual_hitting_density {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hcomplete : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (a : ℝ) (ha : a ≠ 0) :
    P.map (brownianLevelHittingReal B a) = volume.withDensity (brownianLevyDensity a) := by
  rw [bmdens_inverse_square_law P F hcomplete B hB hm a]
  have hmap : P.map (fun ω => a^2/(B 1 ω)^2) =
      (P.map (B 1)).map (levyInverseSquare a) := by
    have hmeas : Measurable (levyInverseSquare a) := by unfold levyInverseSquare; fun_prop
    exact (Measure.map_map hmeas (hm 1)).symm
  rw [hmap, (hB.toIsPreBrownianReal.hasLaw_eval 1).map_eq]
  exact gaussianInverseSquare_map_eq_levyDensity ha

/-- Literal bmdens(ii): EVERY real level has the inverse-square law, and each
nonzero level has the displayed supported density. The zero level remains
atomic, as the source explicitly requires. -/
theorem bmdens_source_item_two {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (hcomplete : BrownianCompleteFiltration P F)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t)) :
    (∀ a : ℝ, P.map (brownianLevelHittingReal B a) = P.map (fun ω => a^2/(B 1 ω)^2)) ∧
    (∀ a : ℝ, a ≠ 0 → P.map (brownianLevelHittingReal B a) =
      volume.withDensity (brownianLevyDensity a)) :=
  ⟨bmdens_inverse_square_law P F hcomplete B hB hm,
    bmdens_actual_hitting_density P F hcomplete B hB hm⟩
end ProSto.Brownian
