import ProSto.Appendices.SourceTotalVariationFormulas

/-! Full five-clause source lemma `ch-appendices.tex:vt`, for arbitrary
probability measures on the original countable state space. -/
open MeasureTheory
noncomputable section
namespace ProSto.Appendices
universe u v
variable {E : Type u} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- All five source formulas, including actual attaining set/test and
actual optimal coupling with comparison to every pair on any sample space. -/
theorem vt_full_source_theorem (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (let A := {x | sourceProbabilityMass μ x ≥ sourceProbabilityMass ν x}
     sourceTotalVariation μ ν = |(μ A).toReal - (ν A).toReal|) ∧
    (sourceTotalVariation μ ν = sSup (sourceBoundedTestValues μ ν) / 2 ∧
      (let f := setSignFunction {x | sourceProbabilityMass μ x ≥ sourceProbabilityMass ν x}
       sourceTotalVariation μ ν = |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| / 2)) ∧
    (sourceTotalVariation μ ν =
      (∑' x, |sourceProbabilityMass μ x - sourceProbabilityMass ν x|) / 2) ∧
    (sourceTotalVariation μ ν =
       1 - ∑' x, min (sourceProbabilityMass μ x) (sourceProbabilityMass ν x)) ∧
    (sourceTotalVariation μ ν = 1 ↔ Disjoint {x | μ {x} ≠ 0} {x | ν {x} ≠ 0}) ∧
    (∃ J : Measure (E × E), IsProbabilityMeasure J ∧
      J.map Prod.fst = μ ∧ J.map Prod.snd = ν ∧
      (J {z | z.1 ≠ z.2}).toReal = sourceTotalVariation μ ν ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X Y : Ω → E), Measurable X → Measurable Y →
        P.map X = μ → P.map Y = ν →
        sourceTotalVariation μ ν ≤ (P {ω | X ω ≠ Y ω}).toReal) := by
  exact ⟨sourceTotalVariation_attained μ ν, sourceTotalVariation_duality μ ν,
    sourceTotalVariation_halfL1 μ ν, (sourceTotalVariation_overlap μ ν).1,
    (sourceTotalVariation_overlap μ ν).2, sourceTotalVariation_optimal_coupling μ ν⟩

end ProSto.Appendices
