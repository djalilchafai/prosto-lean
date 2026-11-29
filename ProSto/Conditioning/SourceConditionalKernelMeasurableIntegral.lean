import ProSto.Conditioning.ConditionalKernelConditionalExpectation

/-! Source occurrence `ch-conditionnement.tex:claim-869-141`, lines 881–884.
For a measurable probability kernel, integrating a measurable positive or
bounded real test function against each row gives a measurable function of the
conditioning parameter. The positive extended-valued case uses kernel
Tonelli; the real case uses strong measurability and the kernel integral
measurability theorem. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Conditioning

variable {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]

/-- A Markov kernel has the two structural properties in the source's
definition: measurable evaluation on every measurable event and a probability
measure in every fiber. -/
theorem source_conditionalKernel_event_measurable_and_probability
    (K : Kernel F E) [IsMarkovKernel K] :
    (∀ A, MeasurableSet A → Measurable (fun y => K y A)) ∧
      ∀ y, IsProbabilityMeasure (K y) := by
  constructor
  · intro A hA
    exact Kernel.measurable_coe K hA
  · intro y
    exact IsMarkovKernel.isProbabilityMeasure y

/-- The extended integral of a nonnegative measurable test against a kernel
is measurable in the kernel parameter. -/
theorem source_conditionalKernel_measurable_lintegral
    (K : Kernel F E) [IsSFiniteKernel K]
    (φ : E → ℝ≥0∞) (hφ : Measurable φ) :
    Measurable (fun y => ∫⁻ x, φ x ∂K y) := by
  exact hφ.comp measurable_snd |>.lintegral_kernel_prod_right'

/-- For a real measurable test function, its kernel integral is measurable in
the kernel parameter. In particular this applies to the bounded test
functions in the source's conditional-law discussion. -/
theorem source_conditionalKernel_measurable_integral
    (K : Kernel F E) [IsSFiniteKernel K]
    (φ : E → ℝ) (hφ : Measurable φ) :
    Measurable (fun y => ∫ x, φ x ∂K y) := by
  exact hφ.stronglyMeasurable.integral_kernel.measurable

end ProSto.Conditioning
