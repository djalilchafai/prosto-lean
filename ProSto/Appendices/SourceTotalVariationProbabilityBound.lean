import ProSto.Appendices.SourceTotalVariationFormulas

/-! A direct original-measure proof of the `[0,1]` bound stated with the
set-supremum definition of total variation in `ch-appendices.tex`, lines 6–12.
The half-`ℓ¹` formula is used only after the probability-mass normalization has
been derived from the original measures. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Appendices

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

omit [Countable E] [MeasurableSingletonClass E] in
/-- The original-measure definition is literally the source supremum over all
events, with each event mass converted to its real value. -/
theorem sourceTotalVariation_eq_eventSup (μ ν : Measure E) :
    sourceTotalVariation μ ν =
      sSup (Set.range fun A : Set E => |(μ A).toReal - (ν A).toReal|) := rfl

/-- The source total-variation quantity for probability measures belongs to
`[0,1]`; the probability-mass normalizations are derived from `μ` and `ν`. -/
theorem sourceTotalVariation_mem_Icc (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    sourceTotalVariation μ ν ∈ Set.Icc 0 1 := by
  rw [sourceTotalVariation_halfL1]
  constructor
  · positivity
  · let p := sourceProbabilityMass μ
    let q := sourceProbabilityMass ν
    have hp := sourceProbabilityMass_hasSum μ
    have hq := sourceProbabilityMass_hasSum ν
    have hp_nonneg (x : E) : 0 ≤ p x := by
      dsimp [p, sourceProbabilityMass]
      exact ENNReal.toReal_nonneg
    have hq_nonneg (x : E) : 0 ≤ q x := by
      dsimp [q, sourceProbabilityMass]
      exact ENNReal.toReal_nonneg
    have hdiff : Summable (fun x => |p x - q x|) :=
      (hp.summable.sub hq.summable).abs
    have hsum : Summable (fun x => p x + q x) :=
      hp.summable.add hq.summable
    have hpoint (x : E) : |p x - q x| ≤ p x + q x := by
      rw [abs_le]
      constructor <;> linarith [hp_nonneg x, hq_nonneg x]
    have htotal : (∑' x, (p x + q x)) = 2 := by
      calc
        (∑' x, (p x + q x)) = (∑' x, p x) + (∑' x, q x) :=
          Summable.tsum_add hp.summable hq.summable
        _ = 2 := by
          change (∑' x, (sourceProbabilityMass μ x)) +
            (∑' x, (sourceProbabilityMass ν x)) = 2
          rw [hp.tsum_eq, hq.tsum_eq]
          norm_num
    have hbound : (∑' x, |p x - q x|) ≤ 2 := by
      calc
        (∑' x, |p x - q x|) ≤ ∑' x, (p x + q x) :=
          Summable.tsum_le_tsum hpoint hdiff hsum
        _ = 2 := htotal
    change (∑' x, |p x - q x|) / 2 ≤ 1
    linarith

end ProSto.Appendices
