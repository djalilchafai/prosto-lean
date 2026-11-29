import ProSto.Brownian.WienerIntegralFiniteGaussian
import ProSto.Brownian.WienerIntegralInnerIdentity

/-! Full source theorem `wieneri` (ch-brownien.tex 1937–1965) and its
immediately following Gaussian-space assertion. Construction proceeds from
actual Brownian interval sums through dense L² completion. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)

theorem sourceWienerIntegralToGaussianSpan_unique
    (J : SourceWienerHilbert →L[ℝ] sourceWienerGaussianSpan P B hB)
    (hJ : ∀ s t : ℝ≥0,s ≤ t →
      (J (sourceWienerClosedInterval s t)).val =
        sourceWienerBrownianLp P B hB t-sourceWienerBrownianLp P B hB s) :
    J = (sourceWienerIntegralToGaussianSpan P B hB).toContinuousLinearMap := by
  have he := sourceWienerIntegral_unique P B hB
    ((sourceWienerGaussianSpan P B hB).subtypeL.comp J) (fun t => by
      have ht := hJ 0 t (by positivity)
      rw [sourceWienerBrownianLp_zero,sub_zero,sourceWienerClosedInterval_eq] at ht
      exact ht)
  apply ContinuousLinearMap.ext
  intro f
  apply Subtype.ext
  exact congrArg (fun L : SourceWienerHilbert →L[ℝ] Lp ℝ 2 P => L f) he

theorem sourceWienerGaussianSpan_finite_gaussian {ι : Type*} [Fintype ι]
    (g : ι → sourceWienerGaussianSpan P B hB) :
    HasGaussianLaw (fun ω i => (g i).val ω) P := by
  have h := sourceWienerVariable_finite_gaussian P B hB
    (fun i => (sourceWienerIntegralEquiv P B hB).symm (g i))
  have he (i : ι) : sourceWienerIntegral P B hB
      ((sourceWienerIntegralEquiv P B hB).symm (g i)) = (g i).val :=
    congrArg Subtype.val ((sourceWienerIntegralEquiv P B hB).apply_symm_apply (g i))
  simpa only [sourceWienerVariable,he] using h

/-- Unique continuous linear bijection onto the original closed Brownian
span, closed-interval evaluation, every printed isometry identity, the exact
scalar Gaussian law, and joint Gaussianity of every finite family in G. -/
theorem wieneri_full_source_theorem :
    (∃! J : SourceWienerHilbert →L[ℝ] sourceWienerGaussianSpan P B hB,
      Function.Bijective J ∧ ∀ s t : ℝ≥0,s ≤ t →
        (J (sourceWienerClosedInterval s t)).val =
          sourceWienerBrownianLp P B hB t-sourceWienerBrownianLp P B hB s) ∧
    (∀ f g : SourceWienerHilbert,
      inner ℝ (sourceWienerIntegralToGaussianSpan P B hB f)
        (sourceWienerIntegralToGaussianSpan P B hB g) = inner ℝ f g ∧
      (∫ ω,sourceWienerVariable P B hB f ω * sourceWienerVariable P B hB g ω ∂P) = inner ℝ f g ∧
      inner ℝ f g = ∫ x in Ici (0 : ℝ),f x * g x) ∧
    (∀ f,HasLaw (sourceWienerVariable P B hB f) (gaussianReal 0 (‖f‖₊^2)) P) ∧
    (∀ {ι : Type} [Fintype ι] (g : ι → sourceWienerGaussianSpan P B hB),
      HasGaussianLaw (fun ω i => (g i).val ω) P) := by
  refine ⟨?_,?_,sourceWienerVariable_law P B hB,?_⟩
  · refine ⟨(sourceWienerIntegralToGaussianSpan P B hB).toContinuousLinearMap,⟨?_,?_⟩,?_⟩
    · exact ⟨(sourceWienerIntegralToGaussianSpan P B hB).injective,
        sourceWienerIntegralToGaussianSpan_surjective P B hB⟩
    · intro s t hst
      change sourceWienerIntegral P B hB (sourceWienerClosedInterval s t) = _
      rw [sourceWienerClosedInterval_eq]
      exact sourceWienerIntegral_interval P B hB hst
    · intro J hJ
      exact sourceWienerIntegralToGaussianSpan_unique P B hB J hJ.2
  · intro f g
    exact ⟨(sourceWienerIntegralToGaussianSpan P B hB).inner_map_map f g,
      sourceWienerIntegral_product_integral P B hB f g,sourceWienerHilbert_inner_integral f g⟩
  · intro ι _ g
    exact sourceWienerGaussianSpan_finite_gaussian P B hB g

end ProSto.Brownian
