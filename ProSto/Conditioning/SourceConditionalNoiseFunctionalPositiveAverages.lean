import ProSto.Conditioning.SourceConditionalNoiseFunctionalBoundedDomain
import ProSto.Conditioning.SourcePositiveConditionalTruncation

/-! The unrestricted positive continuation of archive583–587: actual
bounded real truncations and ordinary parameter MCT, including infinite
values and infinite means. No truncation/row-moment/limit contract is input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Conditioning

 theorem sourceNoiseFunctional_clip_measurable {α : Type*} [MeasurableSpace α]
    (f : α → ℝ≥0∞) (hf : Measurable f) (n : ℕ) :
    Measurable (sourcePositiveTruncation f n) :=
  ENNReal.measurable_toReal.comp (hf.min measurable_const)

 theorem sourceNoiseFunctional_clip_bound {α : Type*} (f : α → ℝ≥0∞) (n : ℕ) (a : α) :
    ‖sourcePositiveTruncation f n a‖ ≤ (n : ℝ) := by
  rw [sourcePositiveTruncation,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right (f a) (n : ℝ≥0∞))
  simpa using h

 theorem sourceNoiseFunctional_positive_average_iSup
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (hX : Measurable X)
    (f : E × F → ℝ≥0∞) (hf : Measurable f) (y : F) :
    (⨆ n, ENNReal.ofReal (sourceConditionalNoiseSignedAverage P X (sourcePositiveTruncation f n) y))=
      sourceConditionalNoisePositiveAverage P X f y := by
  have hEmb (n : ℕ) : ENNReal.ofReal
      (sourceConditionalNoiseSignedAverage P X (sourcePositiveTruncation f n) y)=
      ∫⁻ ω, ENNReal.ofReal (sourcePositiveTruncation f n (X ω,y)) ∂P := by
    exact ofReal_integral_eq_lintegral_ofReal
      (sourceNoiseFunctional_row_integrable P X hX _ (sourceNoiseFunctional_clip_measurable f hf n)
        n (sourceNoiseFunctional_clip_bound f n) y)
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have hm (n : ℕ) : Measurable (fun ω => ENNReal.ofReal (sourcePositiveTruncation f n (X ω,y))) :=
    ENNReal.measurable_ofReal.comp ((sourceNoiseFunctional_clip_measurable f hf n).comp
      (hX.prodMk measurable_const))
  have hMono (n : ℕ) : ∀ᵐ ω ∂P, ENNReal.ofReal (sourcePositiveTruncation f n (X ω,y)) ≤
      ENNReal.ofReal (sourcePositiveTruncation f (n+1) (X ω,y)) :=
    Eventually.of_forall fun ω => ENNReal.ofReal_le_ofReal
      (sourcePositiveTruncation_mono f (Nat.le_succ n) (X ω,y))
  calc
    _ = ⨆ n, ∫⁻ ω, ENNReal.ofReal (sourcePositiveTruncation f n (X ω,y)) ∂P := iSup_congr hEmb
    _ = ∫⁻ ω, ⨆ n, ENNReal.ofReal (sourcePositiveTruncation f n (X ω,y)) ∂P :=
      (lintegral_iSup_ae hm hMono).symm
    _ = _ := lintegral_congr_ae (Eventually.of_forall fun ω => sourcePositiveTruncation_iSup f (X ω,y))

end ProSto.Conditioning
