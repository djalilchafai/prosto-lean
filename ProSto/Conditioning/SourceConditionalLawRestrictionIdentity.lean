import Mathlib

/-! The conditioning identities in the skipped source remark
`ch-conditionnement.tex:claim-169-55/56` (lines 172–195): conditioning the
original space on `X ∈ F` and then pushing `X` forward gives the conditional
law of its original distribution on `F`; measurable subsets of the restricted
value space have the stated normalized mass. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- Restricting and renormalizing the original space on `X ∈ F`, then taking
the law of `X`, is the same measure as conditioning the original law of `X`
on `F`. -/
theorem source_conditionalLaw_restriction_identity
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : Ω → E) (hX : Measurable X)
    (F : Set E) (hF : MeasurableSet F) :
    (P[| X ⁻¹' F]).map X = (P.map X)[| F] := by
  apply Measure.ext
  intro G hG
  have hXG : MeasurableSet (X ⁻¹' G) := hG.preimage hX
  have hFmeetG : MeasurableSet (F ∩ G) := hF.inter hG
  rw [Measure.map_apply hX hG, cond_apply' hXG P,
    cond_apply' hG (P.map X), Measure.map_apply hX hF,
    Measure.map_apply hX hFmeetG]
  congr 2

/-- Under the source's strict positive-mass hypothesis, both sides of the
restriction identity are genuine probability laws. -/
theorem source_conditionalLaw_restriction_isProbability
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (hX : Measurable X)
    (F : Set E) (hF : MeasurableSet F)
    (hpos : 0 < P (X ⁻¹' F)) :
    IsProbabilityMeasure (P[| X ⁻¹' F]) ∧
      IsProbabilityMeasure ((P.map X)[| F]) := by
  have hmap : (P.map X) F = P (X ⁻¹' F) := Measure.map_apply hX hF
  constructor
  · exact cond_isProbabilityMeasure (ne_of_gt hpos)
  · exact cond_isProbabilityMeasure (ne_of_gt (hmap.symm ▸ hpos))

/-- Viewing the conditioned law on the restricted value space `F`, every
measurable subset `H ⊆ F` has mass `μ(H) / μ(F)`. -/
theorem source_conditionalLaw_restricted_codomain_apply
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (X : Ω → E)
    (F H : Set E) (hH : MeasurableSet H)
    (hHF : H ⊆ F) :
    (P.map X)[H | F] = (P.map X H) / (P.map X F) := by
  rw [cond_apply' hH (P.map X), ENNReal.div_eq_inv_mul]
  congr 1
  rw [Set.inter_eq_right.mpr hHF]

end ProSto.Conditioning
