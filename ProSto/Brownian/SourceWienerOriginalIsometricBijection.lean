import ProSto.Brownian.WienerIntegralFullSourceTheorem

/-! The continuous linear bijection determined by the actual increments on
the original sample space, its scalar law and finite joint laws in its range. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace ProSto.Brownian

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)

/-- The uniqueness premise and the conclusion both use the actual original
sample increments for every individual closed interval. -/
theorem source_wiener_original_unique_bijection :
    ∃! J : SourceWienerHilbert →L[ℝ] sourceWienerGaussianSpan P B hB,
      Function.Bijective J ∧ ∀ s t : ℝ≥0, s ≤ t →
        (J (sourceWienerClosedInterval s t)).val =ᵐ[P] fun ω => B t ω - B s ω := by
  refine ⟨(sourceWienerIntegralToGaussianSpan P B hB).toContinuousLinearMap, ⟨?_, ?_⟩, ?_⟩
  · exact ⟨(sourceWienerIntegralToGaussianSpan P B hB).injective,
      sourceWienerIntegralToGaussianSpan_surjective P B hB⟩
  · intro s t hst
    exact sourceWienerIntegral_closed_interval_ae P B hB hst
  · rintro J ⟨_, hJ⟩
    apply sourceWienerIntegralToGaussianSpan_unique P B hB J
    intro s t hst
    exact Lp.ext ((hJ s t hst).trans (sourceWienerBrownianLp_increment_ae P B hB s t).symm)

/-- All four quantities in the printed isometry display, in their original
order, followed by the exact Gaussian law (including f=0). -/
theorem source_wiener_original_inner_and_law (f g : SourceWienerHilbert) :
    let I := sourceWienerIntegralToGaussianSpan P B hB
    let X := sourceWienerVariable P B hB
    inner ℝ (I f) (I g) = ∫ ω, X f ω * X g ω ∂P ∧
    (∫ ω, X f ω * X g ω ∂P) = ∫ t in Ici (0 : ℝ), f t * g t ∧
    (∫ t in Ici (0 : ℝ), f t * g t) = inner ℝ f g ∧
    HasLaw (X f) (gaussianReal 0 (‖f‖₊^2)) P := by
  have he := sourceWienerIntegral_product_integral P B hB f g
  have ht := sourceWienerHilbert_inner_integral f g
  exact ⟨((sourceWienerIntegralToGaussianSpan P B hB).inner_map_map f g).trans he.symm,
    he.trans ht, ht.symm, sourceWienerVariable_law P B hB f⟩

/-- Any finite family of actual random variables representing elements of
the closed L² span is jointly Gaussian on the original sample space. -/
theorem source_wiener_original_closed_span_joint_gaussian {ι : Type*} [Fintype ι]
    (Z : ι → Ω → ℝ) (Y : ι → sourceWienerGaussianSpan P B hB)
    (hZ : ∀ i, Z i =ᵐ[P] (Y i).val) :
    HasGaussianLaw (fun ω i => Z i ω) P := by
  apply (sourceWienerGaussianSpan_finite_gaussian P B hB Y).congr
  filter_upwards [ae_all_iff.mpr hZ] with ω hω
  exact funext fun i => (hω i).symm

end ProSto.Brownian
