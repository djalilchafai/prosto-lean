import ProSto.Conditioning.SourceConditionalNoiseAverage
import ProSto.Conditioning.SourceSignedConditionalConstruction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual bounded input/parameter domains for the functional-class route.
All section and observation integrabilities, parameter-average bounds and
bounded-limit convergence are derived from the actual measurable functions. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Conditioning

 theorem sourceNoiseFunctional_row_integrable
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (hX : Measurable X)
    (f : E × F → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ p, ‖f p‖ ≤ C) (y : F) :
    Integrable (fun ω => f (X ω,y)) P := by
  exact Integrable.of_bound (hf.comp (hX.prodMk measurable_const)).aestronglyMeasurable C
    (Eventually.of_forall fun ω => hb (X ω,y))

 theorem sourceNoiseFunctional_observation_integrable
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (f : E × F → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ p, ‖f p‖ ≤ C) :
    letI : MeasurableSpace Ω := mΩ
    Integrable (fun ω => f (X ω,Y ω)) P := by
  letI : MeasurableSpace Ω := mΩ
  exact Integrable.of_bound (hf.comp (hX.prodMk (hY.mono hB le_rfl))).aestronglyMeasurable C
    (Eventually.of_forall fun ω => hb (X ω,Y ω))

 theorem sourceNoiseFunctional_average_bound
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E)
    (f : E × F → ℝ) (C : ℝ) (hb : ∀ p, ‖f p‖ ≤ C) (y : F) :
    ‖sourceConditionalNoiseSignedAverage P X f y‖ ≤ C := by
  simpa only [sourceConditionalNoiseSignedAverage,probReal_univ,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=P) (f:=fun ω => f (X ω,y))
      (Eventually.of_forall fun ω => hb (X ω,y)))

 theorem sourceNoiseFunctional_average_observation_integrable
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (hX : Measurable[mΩ] X) (hY : Measurable[B] Y)
    (f : E × F → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ p, ‖f p‖ ≤ C) :
    letI : MeasurableSpace Ω := mΩ
    Integrable (fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)) P := by
  letI : MeasurableSpace Ω := mΩ
  exact Integrable.of_bound
    ((sourceConditionalNoiseSignedAverage_measurable P X hX f hf).comp (hY.mono hB le_rfl)).aestronglyMeasurable C
      (Eventually.of_forall fun ω => sourceNoiseFunctional_average_bound P X f C hb (Y ω))

 theorem sourceNoiseFunctional_average_limit
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (hX : Measurable X)
    (f : ℕ → E × F → ℝ) (g : E × F → ℝ) (hf : ∀ n, Measurable (f n))
    (C : ℝ) (hb : ∀ n p, ‖f n p‖ ≤ C)
    (ht : ∀ p, Tendsto (fun n => f n p) atTop (𝓝 (g p))) (y : F) :
    Tendsto (fun n => sourceConditionalNoiseSignedAverage P X (f n) y) atTop
      (𝓝 (sourceConditionalNoiseSignedAverage P X g y)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ : Ω => C)
    (fun n => ((hf n).comp (hX.prodMk measurable_const)).aestronglyMeasurable) (integrable_const C)
    (fun n => Eventually.of_forall fun ω => hb n (X ω,y))
  exact Eventually.of_forall fun ω => ht (X ω,y)

def SourceNoiseFunctionalBoundedClass
    {Ω E F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : MeasurableSpace Ω) (hB : B ≤ mΩ)
    (X : Ω → E) (Y : Ω → F) (f : E × F → ℝ) : Prop :=
  letI : MeasurableSpace Ω := mΩ
  Measurable f ∧ (∃ C : ℝ, ∀ p, ‖f p‖ ≤ C) ∧
    ∃ hi : Integrable (fun ω => f (X ω,Y ω)) P,
      sourceSignedConditionalCandidate P B hB (fun ω => f (X ω,Y ω)) hi =ᵐ[P]
        fun ω => sourceConditionalNoiseSignedAverage P X f (Y ω)

end ProSto.Conditioning
