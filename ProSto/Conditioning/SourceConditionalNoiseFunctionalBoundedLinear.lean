import ProSto.Conditioning.SourceConditionalNoiseFunctionalBoundedDomain
import ProSto.Conditioning.SourceSignedConditionalBasicProperties

/-! The actual bounded conditional-noise class is linear, as asserted in
archive583. All input/row integrabilities and average linearities are derived;
no desired conditional-identity or linearity contract is a source premise. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace ProSto.Conditioning

 theorem sourceNoiseFunctionalBoundedClass_const
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (c : ℝ) :
    SourceNoiseFunctionalBoundedClass (mΩ:=mΩ) P B hB X Y (fun _ => c) := by
  letI : MeasurableSpace Ω := mΩ
  refine ⟨measurable_const,⟨‖c‖,fun _ => le_rfl⟩,integrable_const c,?_⟩
  simpa [sourceConditionalNoiseSignedAverage] using sourceSignedCandidate_const P B hB c

 theorem sourceNoiseFunctionalBoundedClass_add
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X)
    (f g : E × F → ℝ)
    (hF : SourceNoiseFunctionalBoundedClass (mΩ:=mΩ) P B hB X Y f)
    (hG : SourceNoiseFunctionalBoundedClass (mΩ:=mΩ) P B hB X Y g) :
    SourceNoiseFunctionalBoundedClass (mΩ:=mΩ) P B hB X Y (fun p => f p+g p) := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨hf,⟨Cf,hbf⟩,hfi,hfe⟩ := hF
  obtain ⟨hg,⟨Cg,hbg⟩,hgi,hge⟩ := hG
  refine ⟨hf.add hg,⟨Cf+Cg,fun p => (norm_add_le _ _).trans (add_le_add (hbf p) (hbg p))⟩,
    hfi.add hgi,?_⟩
  have ha := sourceSignedCandidate_add P B hB (fun ω => f (X ω,Y ω)) (fun ω => g (X ω,Y ω)) hfi hgi
  have hAvg (y : F) : sourceConditionalNoiseSignedAverage P X (fun p => f p+g p) y=
      sourceConditionalNoiseSignedAverage P X f y+sourceConditionalNoiseSignedAverage P X g y :=
    integral_add (sourceNoiseFunctional_row_integrable P X hX f hf Cf hbf y)
      (sourceNoiseFunctional_row_integrable P X hX g hg Cg hbg y)
  filter_upwards [ha,hfe,hge] with ω ha hf hg
  exact ha.trans ((congrArg₂ (fun x y : ℝ => x+y) hf hg).trans (hAvg (Y ω)).symm)

 theorem sourceNoiseFunctionalBoundedClass_smul
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (c : ℝ) (f : E × F → ℝ)
    (hF : SourceNoiseFunctionalBoundedClass (mΩ:=mΩ) P B hB X Y f) :
    SourceNoiseFunctionalBoundedClass (mΩ:=mΩ) P B hB X Y (fun p => c*f p) := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨hf,⟨C,hb⟩,hi,he⟩ := hF
  refine ⟨measurable_const.mul hf,⟨‖c‖*C,?_⟩,hi.const_mul c,?_⟩
  · intro p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb p) (norm_nonneg c)
  · have hs := sourceSignedCandidate_smul P B hB (fun ω => f (X ω,Y ω)) hi c
    filter_upwards [hs,he] with ω hs he
    exact hs.trans ((congrArg (fun x : ℝ => c*x) he).trans
      (integral_const_mul c (fun v => f (X v,Y ω))).symm)

end ProSto.Conditioning
