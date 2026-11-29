import ProSto.Conditioning.SourceConditionalEnlargementSigned
import ProSto.Conditioning.ConditionalExpectationSourceTheorem

/-! Positive source enlargement603–619 on the full ENNReal input class.
The actual source candidate is the supremum of its bounded real projected
truncations. Their enlargement identities are derived individually; no
finite-mean or sigma-finiteness condition is added to the original input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

 theorem sourcePositiveCandidate_enlargement
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B C : MeasurableSpace Ω) (hB : B ≤ mΩ) (hC : C ≤ mΩ)
    (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X)
    (hIndep : Indep C (MeasurableSpace.comap X inferInstance ⊔ B) P) :
    letI : MeasurableSpace Ω := mΩ
    sourcePositiveConditionalCandidate P (B ⊔ C) (sup_le hB hC) X hX =ᵐ[P]
      sourcePositiveConditionalCandidate P B hB X hX := by
  letI : MeasurableSpace Ω := mΩ
  have hp (n : ℕ) :
      sourceL2ConditionalProjection P (B ⊔ C) (sup_le hB hC) (sourcePositiveTruncation X n)
        (sourcePositiveTruncation_memLp P X hX n) =ᵐ[P]
      sourceL2ConditionalProjection P B hB (sourcePositiveTruncation X n)
        (sourcePositiveTruncation_memLp P X hX n) := by
    have hmBase : Measurable[MeasurableSpace.comap X inferInstance] X :=
      Measurable.of_comap_le le_rfl
    have hmT : Measurable[MeasurableSpace.comap X inferInstance] (sourcePositiveTruncation X n) :=
      ENNReal.measurable_toReal.comp (hmBase.min measurable_const)
    have hind : Indep C (MeasurableSpace.comap (sourcePositiveTruncation X n) inferInstance ⊔ B) P :=
      indep_of_indep_of_le_right hIndep (sup_le (hmT.comap_le.trans le_sup_left) le_sup_right)
    have hi := sourcePositiveTruncation_memLp P X hX n
    exact (sourceSignedCandidate_ae_eq_L2Projection P (B ⊔ C) (sup_le hB hC) _ hi).symm.trans
      ((sourceSignedCandidate_enlargement P B C hB hC _
        (hi.integrable (by norm_num)) hind).trans
          (sourceSignedCandidate_ae_eq_L2Projection P B hB _ hi))
  filter_upwards [ae_all_iff.mpr hp] with ω hω
  exact iSup_congr fun n => congrArg ENNReal.ofReal (hω n)

end ProSto.Conditioning
