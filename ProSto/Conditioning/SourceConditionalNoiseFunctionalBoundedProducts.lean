import ProSto.Conditioning.SourceConditionalNoiseFunctionalBoundedDomain
import ProSto.Conditioning.SourceConditionalIndependentMean
import ProSto.Conditioning.SourceConditionalMultiplierSignedPullout

/-! The genuine bounded product seed and its multiplicative stability in
archive583–585. Independence, ordinary row integration and the actual
source extraction theorem derive the seed; no desired noise identity is
assumed for the product or for arbitrary functions. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace ProSto.Conditioning

 theorem sourceNoiseFunctional_separable_product_mul
    {E F : Type*} (f g : E → ℝ) (u v : F → ℝ) :
    (fun p : E × F => (f p.1*u p.2)*(g p.1*v p.2))=
      fun p => (f p.1*g p.1)*(u p.2*v p.2) := by
  funext p
  ring

 theorem sourceNoiseFunctionalBoundedClass_product
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (hIndep : Indep (MeasurableSpace.comap X inferInstance) B P)
    (f : E → ℝ) (g : F → ℝ) (hf : Measurable f) (hg : Measurable g)
    (Cf Cg : ℝ) (hbf : ∀ x, ‖f x‖ ≤ Cf) (hbg : ∀ y, ‖g y‖ ≤ Cg) :
    SourceNoiseFunctionalBoundedClass (mΩ:=mΩ) P B hB X Y (fun p => f p.1*g p.2) := by
  letI : MeasurableSpace Ω := mΩ
  have hm : Measurable (fun p : E × F => f p.1*g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hb (p : E × F) : ‖f p.1*g p.2‖ ≤ max Cf 0*max Cg 0 := by
    rw [norm_mul]
    exact mul_le_mul ((hbf _).trans (le_max_left Cf 0)) ((hbg _).trans (le_max_left Cg 0))
      (norm_nonneg _) (le_max_right Cf 0)
  have hi : Integrable (fun ω => f (X ω)*g (Y ω)) P :=
    sourceNoiseFunctional_observation_integrable P B hB X Y hX hY _ hm _ hb
  refine ⟨hm,⟨_,hb⟩,hi,?_⟩
  have hfi : Integrable (fun ω => f (X ω)) P :=
    Integrable.of_bound (hf.comp hX).aestronglyMeasurable Cf (Eventually.of_forall fun ω => hbf (X ω))
  have hfσ : Measurable[MeasurableSpace.comap X inferInstance] (fun ω => f (X ω)) :=
    hf.comp (Measurable.of_comap_le le_rfl)
  have hindf := indep_of_indep_of_le_left hIndep hfσ.comap_le
  have hmean := sourceSignedCandidate_independent_mean P B hB (fun ω => f (X ω)) hfi hindf
  have hp := sourceSignedCandidate_multiplier_pullout P B hB (fun ω => f (X ω)) (fun ω => g (Y ω))
    (hg.comp hY) hfi hi
  filter_upwards [hp,hmean] with ω hp hm
  calc
    _ = g (Y ω)*sourceSignedConditionalCandidate P B hB (fun v => f (X v)) hfi ω := hp
    _ = g (Y ω)*(∫ v, f (X v) ∂P) := congrArg (fun a : ℝ => g (Y ω)*a) hm
    _ = (∫ v, f (X v) ∂P)*g (Y ω) := mul_comm _ _
    _ = _ := (integral_mul_const (g (Y ω)) (fun v => f (X v))).symm

end ProSto.Conditioning
