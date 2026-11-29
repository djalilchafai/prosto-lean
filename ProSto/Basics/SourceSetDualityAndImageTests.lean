import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Complement duality of event limits and the composition of bounded continuous
tests in the mapping proof, ch-rappels.tex lines 474 and 577–578. -/
open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction
namespace ProSto.Basics

theorem source_complement_liminf_complements {Ω : Type*} (A : ℕ → Set Ω) :
    (liminf (fun n => (A n)ᶜ) atTop)ᶜ = limsup A atTop := by
  simp only [Filter.liminf_compl,Function.comp_def,compl_compl]

/-- Every bounded continuous g pulls back to a bounded continuous g∘f
with the same uniform bound. Applying the source weak convergence to this
very test yields its original-space expectation limit and the image law. -/
theorem source_continuous_mapping_by_bounded_tests {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (h : TendstoInDistribution X atTop Y (fun _ => P) P) (f : ℝ → ℝ) (hf : Continuous f) :
    (∀ g : ℝ →ᵇ ℝ, ∃ k : ℝ →ᵇ ℝ, (∀ z, k z=g (f z)) ∧ ‖k‖≤‖g‖ ∧
      Tendsto (fun n => ∫ ω, g (f (X n ω)) ∂P) atTop (𝓝 (∫ ω, g (f (Y ω)) ∂P))) ∧
    TendstoInDistribution (fun n => f ∘ X n) atTop (f ∘ Y) (fun _ => P) P := by
  have test (g : ℝ →ᵇ ℝ) := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h (g.compContinuous ⟨f,hf⟩)
  constructor
  · intro g
    refine ⟨g.compContinuous ⟨f,hf⟩,fun _ => rfl,?_,test g⟩
    exact (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr fun z => g.norm_coe_le_norm (f z)
  · exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n => hf.measurable.comp_aemeasurable (h.forall_aemeasurable n))
      (hf.measurable.comp_aemeasurable h.aemeasurable_limit)).mpr test

end ProSto.Basics
