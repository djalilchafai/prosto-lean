import ProSto.Conditioning.ConditionalKernelRadonNikodym

/-! Source occurrence `ch-conditionnement.tex:claim-1030-164`, lines
1030–1055. For each rational halfline, its joint-law submeasure is dominated
by the first marginal and has a measurable Radon–Nikodym density in [0,1]. -/

open MeasureTheory Set
open scoped ENNReal

namespace ProSto.Conditioning

/-- Source-facing Radon–Nikodym step for the conditional distribution at a
rational threshold. -/
theorem source_conditionalLaw_rational_density
    {F : Type*} [MeasurableSpace F]
    (ρ : Measure (F × ℝ)) [IsProbabilityMeasure ρ] (r : ℚ) :
    Measurable (jointRationalHalfLineDensity ρ r) ∧
      (∀ y, jointRationalHalfLineDensity ρ r y ≤ 1) ∧
      ∀ B : Set F, MeasurableSet B →
        ρ (B ×ˢ Set.Iic (r : ℝ)) =
          ∫⁻ y in B, jointRationalHalfLineDensity ρ r y ∂jointFirstMarginal ρ := by
  exact exists_jointRationalHalfLineDensity ρ r

end ProSto.Conditioning
