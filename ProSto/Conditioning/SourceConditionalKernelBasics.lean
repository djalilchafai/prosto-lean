import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Source occurrences `ch-conditionnement.tex:claim-888-143/144`, lines
888–906. Markov kernels package measurable event probabilities and probability
measures on every fiber; integration against a kernel preserves measurability
for positive extended-valued and strongly measurable real test functions. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Conditioning

/-- The source's function-based definition of a conditional kernel can be
packaged as Mathlib's `Kernel` exactly when every measurable event has a
measurable evaluation function. -/
noncomputable def sourceConditionalKernelOfFunction
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (κ : F → Measure E)
    (hκ : ∀ A, MeasurableSet A → Measurable (fun y => κ y A)) : Kernel F E :=
  ⟨κ, Measure.measurable_of_measurable_coe κ hκ⟩

/-- If every source kernel fiber is a probability measure, its packaged
Mathlib kernel is a Markov kernel. -/
theorem sourceConditionalKernelOfFunction_isMarkovKernel
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (κ : F → Measure E)
    (hκ : ∀ A, MeasurableSet A → Measurable (fun y => κ y A))
    (hprob : ∀ y, IsProbabilityMeasure (κ y)) :
    IsMarkovKernel (sourceConditionalKernelOfFunction κ hκ) :=
  ⟨hprob⟩

/-- The packaged kernel retains the exact family of measures specified by
the source function `κ`. -/
theorem sourceConditionalKernelOfFunction_apply
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (κ : F → Measure E)
    (hκ : ∀ A, MeasurableSet A → Measurable (fun y => κ y A)) (y : F) :
    sourceConditionalKernelOfFunction κ hκ y = κ y := rfl

/-- The event-probability function of a Markov kernel is measurable. -/
theorem sourceConditionalKernel_eventProbability_measurable
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (K : Kernel F E) [IsMarkovKernel K]
    (A : Set E) (hA : MeasurableSet A) :
    Measurable (fun y => K y A) :=
  K.measurable_coe hA

/-- Every fiber of a Markov kernel is a probability measure. -/
theorem sourceConditionalKernel_fiber_isProbabilityMeasure
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (K : Kernel F E) [hK : IsMarkovKernel K] (y : F) :
    IsProbabilityMeasure (K y) :=
  hK.isProbabilityMeasure y

/-- Integrating a measurable nonnegative extended-valued test function
against a Markov kernel gives a measurable function of the state. -/
theorem sourceConditionalKernel_lintegral_measurable
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (K : Kernel F E) [IsMarkovKernel K]
    (φ : E → ℝ≥0∞) (hφ : Measurable φ) :
    Measurable (fun y => ∫⁻ x, φ x ∂K y) :=
  hφ.lintegral_kernel

/-- A measurable nonnegative real-valued test function has a measurable
extended conditional integral, with the real integral embedded in `ℝ≥0∞`. -/
theorem sourceConditionalKernel_nonnegativeReal_lintegral_measurable
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (K : Kernel F E) [IsMarkovKernel K]
    (φ : E → ℝ) (hφ : Measurable φ) (_hNonneg : ∀ x, 0 ≤ φ x) :
    Measurable (fun y => ∫⁻ x, ENNReal.ofReal (φ x) ∂K y) :=
  (ENNReal.measurable_ofReal.comp hφ).lintegral_kernel

/-- A strongly measurable bounded real test function is integrable on each
fiber of a Markov kernel. -/
theorem sourceConditionalKernel_boundedTest_integrable
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (K : Kernel F E) [hK : IsMarkovKernel K]
    (φ : E → ℝ) (hφ : Measurable φ)
    (C : ℝ) (hBound : ∀ x, ‖φ x‖ ≤ C) (y : F) :
    Integrable φ (K y) := by
  have hFiber : IsProbabilityMeasure (K y) := hK.isProbabilityMeasure y
  letI : IsProbabilityMeasure (K y) := hFiber
  exact (integrable_const C).mono' hφ.stronglyMeasurable.aestronglyMeasurable
    (ae_of_all (K y) hBound)

/-- Integrating a strongly measurable bounded real test function against a
Markov kernel gives a measurable function of the state. -/
theorem sourceConditionalKernel_boundedTest_integral_measurable
    {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    (K : Kernel F E) [IsMarkovKernel K]
    (φ : E → ℝ) (hφ : Measurable φ) :
    Measurable (fun y => ∫ x, φ x ∂K y) :=
  hφ.stronglyMeasurable.integral_kernel.measurable

end ProSto.Conditioning
