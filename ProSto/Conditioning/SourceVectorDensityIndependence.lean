import ProSto.Conditioning.SourceDominatedReferenceGenericIndependence
import ProSto.Conditioning.SourceVectorConditionalExpectation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Source occurrence `ch-conditionnement.tex:claim-881-142`, lines 881–884.

The scalar density/independence criterion extends to a product-density law
on arbitrary measurable coordinate spaces: independence is equivalent to the
normalized conditional density agreeing with the first marginal density for
almost every conditioning value and almost every first-coordinate value.
This applies to finite-dimensional real vector spaces with their usual
Lebesgue reference measures. -/

open MeasureTheory Set
open ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace ProSto.Conditioning

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The first marginal density of a product-space density. -/
noncomputable def sourceDominatedReferenceGenericFirstMarginal
    (ν : Measure β) (f : α × β → ℝ≥0∞) (x : α) : ℝ≥0∞ :=
  ∫⁻ y, f (x, y) ∂ν

/-- For every positive finite second marginal density, equality of the
normalized conditional row and the first marginal law is equivalent to
reference-a.e. equality of their densities. -/
theorem sourceDominatedReferenceGeneric_conditionalKernel_eq_marginal_iff_density_ae
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SigmaFinite μ] [SFinite ν]
    (f : α × β → ℝ≥0∞) (hf : Measurable f)
    (x₀ : α) (y : β)
    (hyPos : 0 < sourceDominatedReferenceSecondMarginal μ f y)
    (hyFinite : sourceDominatedReferenceSecondMarginal μ f y < ∞) :
    sourceDominatedReferenceGenericMarkovKernel μ f hf x₀ y =
        Measure.map Prod.fst ((μ.prod ν).withDensity f) ↔
      ∀ᵐ x ∂μ,
        sourceDominatedReferenceConditionalRowDensity μ f x y =
          sourceDominatedReferenceGenericFirstMarginal ν f x := by
  have hKernel : sourceDominatedReferenceGenericMarkovKernel μ f hf x₀ y =
      sourceDominatedReferenceConditionalRow μ f y := by
    simp [sourceDominatedReferenceGenericMarkovKernel,
      sourceDominatedReferenceGenericMarkovRow,
      sourceConditionalKernelOfFunction, hyPos, hyFinite]
  rw [hKernel, sourceDominatedReferenceConditionalRow,
    sourceDominatedReference_map_fst_eq_withDensity_marginal μ ν f hf]
  have hrow : Measurable (fun x : α =>
      sourceDominatedReferenceConditionalRowDensity μ f x y) :=
    (sourceDominatedReferenceConditionalRowDensity_measurable μ f hf).comp
      (measurable_id.prodMk measurable_const)
  have hfirst : Measurable (sourceDominatedReferenceFirstMarginal ν f) :=
    hf.lintegral_prod_right'
  change μ.withDensity (fun x =>
      sourceDominatedReferenceConditionalRowDensity μ f x y) =
      μ.withDensity (sourceDominatedReferenceFirstMarginal ν f) ↔ _
  rw [withDensity_eq_iff_of_sigmaFinite hrow.aemeasurable hfirst.aemeasurable]
  rfl

/-- Product-density independence is equivalent to equality of the
normalized conditional density and the first marginal density, almost
everywhere in the first coordinate for almost every value under the actual
second marginal law. The countable generating π-system is the standard
uniqueness hypothesis for identifying probability measures from their
measurable-set evaluations. -/
theorem sourceDominatedReferenceGeneric_independence_iff_conditionalDensity_eq_marginal_ae
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SigmaFinite μ] [SFinite ν]
    (f : α × β → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure ((μ.prod ν).withDensity f)]
    (x₀ : α) (C : Set (Set α)) [Countable C]
    (hGen : ‹MeasurableSpace α› = MeasurableSpace.generateFrom C)
    (hPi : IsPiSystem C) :
    Measure.map Prod.swap ((μ.prod ν).withDensity f) =
        (ν.withDensity (sourceDominatedReferenceSecondMarginal μ f)).prod
          (Measure.map Prod.fst ((μ.prod ν).withDensity f)) ↔
      ∀ᵐ y ∂ν.withDensity (sourceDominatedReferenceSecondMarginal μ f),
        ∀ᵐ x ∂μ,
          sourceDominatedReferenceConditionalRowDensity μ f x y =
            sourceDominatedReferenceGenericFirstMarginal ν f x := by
  rw [sourceDominatedReferenceGeneric_independence_iff_kernel_eq_marginal_ae
    μ ν f hf x₀ C hGen hPi]
  let q := sourceDominatedReferenceSecondMarginal μ f
  have hGood : ∀ᵐ y ∂ν.withDensity q, 0 < q y ∧ q y < ∞ := by
    have hpos := sourceDominatedReferenceMarginal_pos_ae μ ν f hf
    have hfiniteRef := sourceDominatedReferenceSecondMarginal_lt_top_ae μ ν f hf
    have hfinite : ∀ᵐ y ∂ν.withDensity q, q y < ∞ := by
      rw [ae_withDensity_iff (sourceDominatedReferenceSecondMarginal_measurable μ f hf)]
      filter_upwards [hfiniteRef] with y hy _
      exact hy
    filter_upwards [hpos, hfinite] with y hyPos hyFinite
    exact ⟨by simpa [q] using hyPos, hyFinite⟩
  constructor
  · intro hKernel
    filter_upwards [hKernel, hGood] with y hyKernel hyGood
    have hyPos : 0 < sourceDominatedReferenceSecondMarginal μ f y := by
      simpa [q] using hyGood.1
    have hyFinite : sourceDominatedReferenceSecondMarginal μ f y < ∞ := by
      simpa [q] using hyGood.2
    exact (sourceDominatedReferenceGeneric_conditionalKernel_eq_marginal_iff_density_ae
      μ ν f hf x₀ y hyPos hyFinite).mp hyKernel
  · intro hDensity
    filter_upwards [hDensity, hGood] with y hyDensity hyGood
    have hyPos : 0 < sourceDominatedReferenceSecondMarginal μ f y := by
      simpa [q] using hyGood.1
    have hyFinite : sourceDominatedReferenceSecondMarginal μ f y < ∞ := by
      simpa [q] using hyGood.2
    exact (sourceDominatedReferenceGeneric_conditionalKernel_eq_marginal_iff_density_ae
      μ ν f hf x₀ y hyPos hyFinite).mpr hyDensity

/-- For an integrable Euclidean-valued observable, the Bochner conditional
expectation agrees coordinatewise almost everywhere with the scalar
conditional expectations used in the source's vector definition. -/
theorem sourceEuclidean_condExp_eq_sourceVector_condExp_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : MeasurableSpace Ω) (p : ℕ)
    (X : Ω → EuclideanSpace ℝ (Fin p)) (hXInt : Integrable X P) :
    ∀ᵐ ω ∂P, ∀ i : Fin p,
      P[(fun z => X z) | B] ω i =
        sourceVectorConditionalExpectation P B p (fun ω i => X ω i) ω i := by
  apply ae_all_iff.mpr
  intro i
  have hcomm := (EuclideanSpace.proj i).comp_condExp_comm (m := B) hXInt
  filter_upwards [hcomm] with ω hω
  change (P[(fun z => X z) | B] ω).ofLp i =
    P[(fun z => X z i) | B] ω at hω
  simpa [sourceVectorConditionalExpectation] using hω

end ProSto.Conditioning
