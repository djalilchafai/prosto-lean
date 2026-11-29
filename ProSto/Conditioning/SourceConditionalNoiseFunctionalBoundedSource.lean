import ProSto.Conditioning.SourceConditionalNoiseFunctionalMonotoneClass
import ProSto.Conditioning.SourceConditionalNoiseFunctionalBoundedLinear
import ProSto.Conditioning.SourceConditionalNoiseFunctionalBoundedProducts
import ProSto.Conditioning.SourceConditionalNoiseFunctionalBoundedLimits

/-! Archived functional-class route583–587, actual bounded real functions.
The source product algebra, linearity and bounded monotone closure are all
derived. The generic theorem then gives the actual source conditional
identity. Positive/unbounded L¹ extensions remain separate obligations. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Conditioning

 theorem sourceNoiseFunctional_bounded_class
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ p, ‖f p‖ ≤ C) :
    SourceNoiseFunctionalBoundedClass (mΩ:=mΩ) P B hB X Y f := by
  letI : MeasurableSpace Ω := mΩ
  apply sourceNoiseFunctional_bounded_monotone_class
    (Set.image2 (· ×ˢ ·) {A : Set E | MeasurableSet A} {D : Set F | MeasurableSet D})
    generateFrom_prod.symm isPiSystem_prod
    (SourceNoiseFunctionalBoundedClass P B hB X Y)
    (sourceNoiseFunctionalBoundedClass_const P B hB X Y)
    (sourceNoiseFunctionalBoundedClass_add P B hB X Y hX)
    (sourceNoiseFunctionalBoundedClass_smul P B hB X Y) ?_ ?_ f hf C hb
  · intro u v K hu hv hm hbound hL ht
    exact sourceNoiseFunctionalBoundedClass_limit P B hB X Y hX hY u v hv K hbound hL ht
  · rintro A ⟨S,hS,T,hT,rfl⟩
    have he : (S ×ˢ T).indicator (fun _ => (1:ℝ))=
        fun p : E × F => S.indicator (fun _ => (1:ℝ)) p.1*T.indicator (fun _ => (1:ℝ)) p.2 := by
      funext p
      by_cases hs : p.1 ∈ S <;> by_cases ht : p.2 ∈ T <;> simp [Set.indicator,hs,ht]
    rw [he]
    apply sourceNoiseFunctionalBoundedClass_product P B hB X Y hX hY hIndep _ _
      (measurable_const.indicator hS) (measurable_const.indicator hT) 1 1
    · intro x; by_cases hx : x ∈ S <;> simp [Set.indicator,hx]
    · intro y; by_cases hy : y ∈ T <;> simp [Set.indicator,hy]

 theorem sourceNoiseFunctional_bounded_source
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E × F → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ p, ‖f p‖ ≤ C) :
    letI : MeasurableSpace Ω := mΩ
    sourceSignedConditionalCandidate P B hB (fun ω => f (X ω,Y ω))
      (sourceNoiseFunctional_observation_integrable P B hB X Y hX hY f hf C hb) =ᵐ[P]
      fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω) := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨hm,hbound,hi,he⟩ := sourceNoiseFunctional_bounded_class P B hB X Y hX hY hIndep f hf C hb
  exact he

end ProSto.Conditioning
