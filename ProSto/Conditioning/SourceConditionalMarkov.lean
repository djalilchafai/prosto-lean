import ProSto.Conditioning.SourceSignedConditionalBasicProperties
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Conditional Markov506–512 on original L1 inputs. Its event needs only
null measurability, so no completeness or raw-measurability premise on X is
introduced. Conditional event probability is the actual constructed source
expectation of the event indicator, with its defining event tests derived. -/
open MeasureTheory Filter Set
noncomputable section
namespace ProSto.Conditioning

 theorem sourceEventIndicator_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) (hA : @NullMeasurableSet Ω mΩ A P) :
    Integrable (A.indicator (fun _ => (1:ℝ))) P := by
  apply Integrable.of_bound (aestronglyMeasurable_const.indicator₀ hA) 1
  exact Eventually.of_forall fun ω => by
    by_cases hω : ω ∈ A <;> simp [Set.indicator,hω]

 def sourceConditionalEventProbability {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (A : Set Ω) (hA : @NullMeasurableSet Ω mΩ A P) : Ω → ℝ :=
  sourceSignedConditionalCandidate P B hB (A.indicator (fun _ => (1:ℝ)))
    (sourceEventIndicator_integrable P A hA)

 theorem sourceConditionalEventProbability_properties {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (A : Set Ω) (hA : @NullMeasurableSet Ω mΩ A P) :
    Measurable[B] (sourceConditionalEventProbability (mΩ:=mΩ) P B hB A hA) ∧
      Integrable (sourceConditionalEventProbability (mΩ:=mΩ) P B hB A hA) P ∧
      (∀ᵐ ω ∂P, 0 ≤ sourceConditionalEventProbability (mΩ:=mΩ) P B hB A hA ω ∧
        sourceConditionalEventProbability (mΩ:=mΩ) P B hB A hA ω ≤ 1) ∧
      ∀ C : Set Ω, MeasurableSet[B] C →
        (∫ ω in C, sourceConditionalEventProbability (mΩ:=mΩ) P B hB A hA ω ∂P) =
          (P (C ∩ A)).toReal := by
  letI : MeasurableSpace Ω := mΩ
  unfold sourceConditionalEventProbability
  let I := A.indicator (fun _ => (1:ℝ))
  have hi := sourceEventIndicator_integrable P A hA
  obtain ⟨hm,hint,ht⟩ := sourceSignedCandidate_properties P B hB I hi
  have hpos : 0 ≤ᵐ[P] I := Eventually.of_forall fun ω => by
    by_cases hω : ω ∈ A <;> simp [I,Set.indicator,hω]
  have hle : I ≤ᵐ[P] fun _ => 1 := Eventually.of_forall fun ω => by
    by_cases hω : ω ∈ A <;> simp [I,Set.indicator,hω]
  have hlo := sourceSignedCandidate_nonneg P B hB I hi hpos
  have hup := sourceSignedCandidate_mono P B hB I (fun _ => 1) hi (integrable_const 1) hle
  have hc := sourceSignedCandidate_const P B hB (1:ℝ)
  refine ⟨hm,hint,?_,?_⟩
  · filter_upwards [hlo,hup,hc] with ω hl hu hc
    exact ⟨hl,by simpa only [hc] using hu⟩
  · intro C hC
    change (∫ ω in C, sourceSignedConditionalCandidate P B hB I hi ω ∂P) = _
    have hrA : NullMeasurableSet A (P.restrict C) := by
      obtain ⟨D,hD,he⟩ := hA
      exact ⟨D,hD,ae_restrict_of_ae he⟩
    rw [ht C hC]
    change (∫ ω in C, A.indicator (fun _ => (1:ℝ)) ω ∂P) = _
    rw [integral_indicator₀ hrA,setIntegral_const]
    simp only [Measure.real,Measure.restrict_apply₀ hrA,smul_eq_mul,mul_one,inter_comm]

 theorem sourceSignedCandidate_markov {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → ℝ) (hX : Integrable X P) (hpos : 0 ≤ᵐ[P] X) (x : ℝ) (hx : 0 < x) :
    sourceConditionalEventProbability (mΩ:=mΩ) P B hB {ω | x ≤ X ω}
      (nullMeasurableSet_le aemeasurable_const hX.aestronglyMeasurable.aemeasurable) ≤ᵐ[P]
      fun ω => sourceSignedConditionalCandidate P B hB X hX ω/x := by
  letI : MeasurableSpace Ω := mΩ
  let A := {ω | x ≤ X ω}
  have hA : @NullMeasurableSet Ω mΩ A P :=
    nullMeasurableSet_le aemeasurable_const hX.aestronglyMeasurable.aemeasurable
  let I := A.indicator (fun _ => (1:ℝ))
  have hi := sourceEventIndicator_integrable P A hA
  have hb : (fun ω => x*I ω) ≤ᵐ[P] X := by
    filter_upwards [hpos] with ω hn
    by_cases hω : ω ∈ A
    · have hv : x ≤ X ω := hω
      simpa only [I,Set.indicator_of_mem hω,mul_one] using hv
    · simpa [I,Set.indicator,hω] using hn
  have hm := sourceSignedCandidate_mono P B hB (fun ω => x*I ω) X (hi.const_mul x) hX hb
  have he := sourceSignedCandidate_smul P B hB I hi x
  filter_upwards [hm,he] with ω hm he
  change sourceSignedConditionalCandidate P B hB I hi ω ≤ _
  rw [he] at hm
  exact (le_div_iff₀ hx).mpr (by simpa only [mul_comm] using hm)

end ProSto.Conditioning
