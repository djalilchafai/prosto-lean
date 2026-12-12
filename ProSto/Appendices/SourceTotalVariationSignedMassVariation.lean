import ProSto.Appendices.SourceTotalVariationFormulas

/-! On a countable discrete space, a finite signed measure is represented by
its summable signed point masses. Its total-variation norm is the supremum of
the absolute masses of events, as in `ch-appendices.tex:14–15`. -/
open MeasureTheory
noncomputable section
namespace ProSto.Appendices

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- Total variation of a signed mass function, defined by the source's
supremum over all events. -/
def sourceSignedMassVariation (η : E → ℝ) : ℝ :=
  sSup (Set.range fun A : Set E => |countableSetMass η A|)

theorem sourceTotalVariation_eq_signedMassVariation
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sourceTotalVariation μ ν = sourceSignedMassVariation
      (fun x => sourceProbabilityMass μ x - sourceProbabilityMass ν x) := by
  rw [sourceTotalVariation_eq_mass]
  unfold setSupTotalVariation sourceSignedMassVariation
  have hA (A : Set E) :
      |countableSetMass (fun x => sourceProbabilityMass μ x -
        sourceProbabilityMass ν x) A| =
      |countableSetMass (sourceProbabilityMass μ) A -
        countableSetMass (sourceProbabilityMass ν) A| := by
    unfold countableSetMass
    exact congrArg abs (Summable.tsum_sub
      ((sourceProbabilityMass_hasSum μ).summable.subtype (· ∈ A))
      ((sourceProbabilityMass_hasSum ν).summable.subtype (· ∈ A)))
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A, hA A⟩
  · rintro ⟨A, rfl⟩
    exact ⟨A, (hA A).symm⟩

end ProSto.Appendices
