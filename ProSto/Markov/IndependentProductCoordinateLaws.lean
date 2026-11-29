import ProSto.Markov.IndependentProductSourceProcess

/-! Source `cv-aper`: equal future coordinate laws when the independent
product chain starts at a diagonal state. This is a statement about laws,
not permanent equality of the two sample paths after they meet. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem canonical_independentProduct_timeLaw
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y=1) (a : E×E) (n : ℕ) :
    Measure.map (fun η : ℕ → E×E => η n)
      (canonicalSourceLawFrom (independentProductKernel K) (independentProductKernel_row_sum K hK) a).measure =
      (transitionRowMeasure (countableKernelPower K n) a.1).prod
        (transitionRowMeasure (countableKernelPower K n) a.2) := by
  letI := transitionRowMeasure_isProbability (countableKernelPower K n) (sourceKernelPower_row_sum K hK n) a.1
  letI := transitionRowMeasure_isProbability (countableKernelPower K n) (sourceKernelPower_row_sum K hK n) a.2
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton b)]
  change (canonicalSourceLawFrom (independentProductKernel K) (independentProductKernel_row_sum K hK) a).measure
    {η | η n=b} = _
  rw [canonicalSourceLawFrom_marginal, independentProductKernel_power]
  have he : ({b} : Set (E×E)) = {b.1} ×ˢ {b.2} := by ext p; simp [Prod.ext_iff]
  rw [he, Measure.prod_prod, source_transitionRowMeasure_singleton, source_transitionRowMeasure_singleton]

theorem canonical_independentProduct_coordinate_laws
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y=1) (a : E×E) (n : ℕ) :
    Measure.map (fun η : ℕ → E×E => (η n).1)
      (canonicalSourceLawFrom (independentProductKernel K) (independentProductKernel_row_sum K hK) a).measure =
      transitionRowMeasure (countableKernelPower K n) a.1 ∧
    Measure.map (fun η : ℕ → E×E => (η n).2)
      (canonicalSourceLawFrom (independentProductKernel K) (independentProductKernel_row_sum K hK) a).measure =
      transitionRowMeasure (countableKernelPower K n) a.2 := by
  letI := transitionRowMeasure_isProbability (countableKernelPower K n) (sourceKernelPower_row_sum K hK n) a.1
  letI := transitionRowMeasure_isProbability (countableKernelPower K n) (sourceKernelPower_row_sum K hK n) a.2
  constructor
  · change Measure.map (Prod.fst ∘ (fun η : ℕ → E×E => η n)) _ = _
    rw [← Measure.map_map measurable_fst (measurable_pi_apply n), canonical_independentProduct_timeLaw K hK a n,
      Measure.map_fst_prod, measure_univ, one_smul]
  · change Measure.map (Prod.snd ∘ (fun η : ℕ → E×E => η n)) _ = _
    rw [← Measure.map_map measurable_snd (measurable_pi_apply n), canonical_independentProduct_timeLaw K hK a n,
      Measure.map_snd_prod, measure_univ, one_smul]

/-- Exact conditional-future law identity used on every meeting-time slice. -/
theorem canonical_independentProduct_diagonal_coordinate_event
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y=1) (z : E) (n : ℕ)
    (C : Set E) (hC : MeasurableSet C) :
    (canonicalSourceLawFrom (independentProductKernel K) (independentProductKernel_row_sum K hK) (z,z)).measure
      {η | (η n).1∈C} =
    (canonicalSourceLawFrom (independentProductKernel K) (independentProductKernel_row_sum K hK) (z,z)).measure
      {η | (η n).2∈C} := by
  have hh := canonical_independentProduct_coordinate_laws K hK (z,z) n
  have he := congrArg (fun ν : Measure E => ν C) (hh.1.trans hh.2.symm)
  have hm₁ : Measurable (fun η : ℕ → E×E => (η n).1) := measurable_fst.comp (measurable_pi_apply n)
  have hm₂ : Measurable (fun η : ℕ → E×E => (η n).2) := measurable_snd.comp (measurable_pi_apply n)
  rw [Measure.map_apply hm₁ hC, Measure.map_apply hm₂ hC] at he
  exact he

end ProSto.Markov
