import ProSto.Conditioning.SourceDominatedReferenceGenericTests
import ProSto.Conditioning.SourceConditionalKernelBasics
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Build the normalized rows of a product-density law into a Markov kernel
and prove the full disintegration identity for arbitrary sigma-finite
reference measures. In particular, the construction applies to finite
dimensional vector-valued coordinates.
-/

open MeasureTheory Set
open ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace ProSto.Conditioning

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Totalize zero or infinite marginal-density rows by a fixed point mass. -/
noncomputable def sourceDominatedReferenceGenericMarkovRow
    (μ : Measure α) (f : α × β → ℝ≥0∞) (y : β) (x₀ : α) : Measure α :=
  if h : 0 < sourceDominatedReferenceSecondMarginal μ f y ∧
      sourceDominatedReferenceSecondMarginal μ f y < ∞ then
    sourceDominatedReferenceConditionalRow μ f y
  else Measure.dirac x₀

/-- The totalized normalized rows form a measurable probability kernel. -/
noncomputable def sourceDominatedReferenceGenericMarkovKernel
    (μ : Measure α) [SFinite μ] (f : α × β → ℝ≥0∞) (hf : Measurable f)
    (x₀ : α) : Kernel β α :=
  sourceConditionalKernelOfFunction
    (sourceDominatedReferenceGenericMarkovRow μ f · x₀) (by
      intro A hA
      let q := sourceDominatedReferenceSecondMarginal μ f
      have hq : Measurable q := sourceDominatedReferenceSecondMarginal_measurable μ f hf
      have hGood : MeasurableSet {y : β | 0 < q y ∧ q y < ∞} := by
        exact (measurableSet_lt measurable_const hq).inter
          (measurableSet_lt hq measurable_const)
      have hRow := sourceDominatedReferenceConditionalRow_apply_measurable μ f hf A hA
      have hEval : (fun y => sourceDominatedReferenceGenericMarkovRow μ f y x₀ A) =
          (fun y => if 0 < q y ∧ q y < ∞ then
            sourceDominatedReferenceConditionalRow μ f y A else Measure.dirac x₀ A) := by
        funext y
        by_cases h : 0 < q y ∧ q y < ∞ <;>
          simp [sourceDominatedReferenceGenericMarkovRow, q, h]
      rw [hEval]
      exact hRow.ite hGood measurable_const)

theorem sourceDominatedReferenceGenericMarkovKernel_isMarkovKernel
    (μ : Measure α) [SFinite μ] (f : α × β → ℝ≥0∞) (hf : Measurable f)
    (x₀ : α) :
    IsMarkovKernel (sourceDominatedReferenceGenericMarkovKernel μ f hf x₀) := by
  apply sourceConditionalKernelOfFunction_isMarkovKernel
  intro y
  unfold sourceDominatedReferenceGenericMarkovRow
  split_ifs with h
  · exact sourceDominatedReferenceConditionalRow_isProbabilityMeasure μ f hf y h.1 h.2
  · exact Measure.dirac.isProbabilityMeasure

theorem sourceDominatedReferenceGenericMarkovKernel_isFiniteKernel
    (μ : Measure α) [SFinite μ] (f : α × β → ℝ≥0∞) (hf : Measurable f)
    (x₀ : α) :
    IsFiniteKernel (sourceDominatedReferenceGenericMarkovKernel μ f hf x₀) := by
  haveI : IsMarkovKernel (sourceDominatedReferenceGenericMarkovKernel μ f hf x₀) :=
    sourceDominatedReferenceGenericMarkovKernel_isMarkovKernel μ f hf x₀
  refine ⟨1, ENNReal.one_lt_top, ?_⟩
  intro y
  exact (sourceDominatedReferenceGenericMarkovKernel_isMarkovKernel μ f hf x₀
    |>.isProbabilityMeasure y).measure_univ.le

/-- The normalized-row kernel disintegrates the product-density law after
swapping coordinates. -/
theorem sourceDominatedReferenceGeneric_swappedLaw_eq_compProd
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : α × β → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((μ.prod ν).withDensity f)] (x₀ : α) :
    Measure.map Prod.swap ((μ.prod ν).withDensity f) =
      (ν.withDensity (sourceDominatedReferenceSecondMarginal μ f)) ⊗ₘ
        sourceDominatedReferenceGenericMarkovKernel μ f hf x₀ := by
  classical
  let ρ := (μ.prod ν).withDensity f
  let q := sourceDominatedReferenceSecondMarginal μ f
  let K := sourceDominatedReferenceGenericMarkovKernel μ f hf x₀
  have hq : Measurable q := sourceDominatedReferenceSecondMarginal_measurable μ f hf
  have hK : IsMarkovKernel K := sourceDominatedReferenceGenericMarkovKernel_isMarkovKernel μ f hf x₀
  letI : IsMarkovKernel K := hK
  letI : IsFiniteKernel K := sourceDominatedReferenceGenericMarkovKernel_isFiniteKernel μ f hf x₀
  letI : SFinite (ν.withDensity q) := inferInstance
  letI : IsProbabilityMeasure (ν.withDensity q) :=
    sourceDominatedReferenceMarginal_isProbabilityMeasure μ ν f hf
  have hRect : ∀ (B : Set β) (A : Set α), MeasurableSet B → MeasurableSet A →
      (Measure.map Prod.swap ρ) (B ×ˢ A) = ((ν.withDensity q) ⊗ₘ K) (B ×ˢ A) := by
    intro B A hB hA
    rw [Measure.map_apply measurable_swap (hB.prod hA)]
    have hPre : Prod.swap ⁻¹' (B ×ˢ A) = A ×ˢ B := by
      ext z
      rcases z with ⟨x, y⟩
      simp [and_comm]
    rw [hPre, Measure.compProd_apply_prod hB hA]
    rw [setLIntegral_withDensity_eq_setLIntegral_mul ν hq (K.measurable_coe hA) hB]
    rw [sourceDominatedReference_rectangle_disintegration μ ν f hf A hA B hB]
    apply setLIntegral_congr_fun_ae hB
    have hFinite := sourceDominatedReferenceSecondMarginal_lt_top_ae μ ν f hf
    filter_upwards [hFinite] with y hyFinite hy
    by_cases hGood : 0 < q y ∧ q y < ∞
    · have hGood' : 0 < sourceDominatedReferenceSecondMarginal μ f y ∧
          sourceDominatedReferenceSecondMarginal μ f y < ∞ := by simpa [q] using hGood
      simp [q, K, sourceDominatedReferenceGenericMarkovKernel,
        sourceDominatedReferenceGenericMarkovRow, sourceConditionalKernelOfFunction,
        hGood']
    · have hZero : q y = 0 := by
        by_contra hne
        exact hGood ⟨pos_iff_ne_zero.mpr hne, hyFinite⟩
      simp [q, K, sourceDominatedReferenceGenericMarkovKernel,
        sourceDominatedReferenceGenericMarkovRow, sourceConditionalKernelOfFunction, hZero]
  have hUniv : (Measure.map Prod.swap ρ) Set.univ = ((ν.withDensity q) ⊗ₘ K) Set.univ := by
    simpa using hRect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
  have hBasic : ∀ s ∈ image2 (· ×ˢ ·)
      {B : Set β | MeasurableSet B} {A : Set α | MeasurableSet A},
      (Measure.map Prod.swap ρ) s = ((ν.withDensity q) ⊗ₘ K) s := by
    intro s hs
    rcases Set.mem_image2.mp hs with ⟨B, hB, A, hA, rfl⟩
    exact hRect B A hB hA
  haveI : IsFiniteMeasure (Measure.map Prod.swap ρ) := by
    refine ⟨?_⟩
    rw [hUniv, Measure.compProd_apply_univ]
    exact measure_lt_top _ _
  exact MeasureTheory.ext_of_generate_finite
    (image2 (· ×ˢ ·) {B : Set β | MeasurableSet B} {A : Set α | MeasurableSet A})
    generateFrom_prod.symm isPiSystem_prod hBasic hUniv

end ProSto.Conditioning
