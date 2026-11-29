import ProSto.Brownian.SourceWienerGaussianGramLaw

/-! English D37. Componentwise expectation of the printed ordered pair and
the scalar product moment proposed for the covariance calculation. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
namespace ProSto.Brownian

theorem english_wiener_tuple_and_product_expectations {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) :
    let X := sourceWienerVariable P B hB
    (∀ f g : SourceWienerHilbert,
      (∫ ω, (X f ω,X g ω) ∂P) = (0,0) ∧
      (∫ ω, X f ω*X g ω ∂P) = inner ℝ f g ∧ covariance (X f) (X g) P = inner ℝ f g) ∧
    (let u := sourceWienerTimeVector 1
     (∫ ω, (X u ω,X u ω) ∂P) = (0,0) ∧ (∫ ω, X u ω*X u ω ∂P) = 1) := by
  let := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let X := sourceWienerVariable P B hB
  have pair (f g : SourceWienerHilbert) : (∫ ω, (X f ω,X g ω) ∂P) = (0,0) := by
    rw [integral_pair (sourceWienerVariable_gaussian P B hB f).integrable
      (sourceWienerVariable_gaussian P B hB g).integrable]
    exact Prod.ext (sourceWienerVariable_integral P B hB f) (sourceWienerVariable_integral P B hB g)
  refine ⟨fun f g => ⟨pair f g,sourceWienerIntegral_product_integral P B hB f g,
    sourceWienerVariable_covariance P B hB f g⟩,pair _ _,?_⟩
  rw [sourceWienerIntegral_product_integral,sourceWienerTimeVector_inner]
  norm_num

end ProSto.Brownian
