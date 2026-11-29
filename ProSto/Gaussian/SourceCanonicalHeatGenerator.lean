import ProSto.Gaussian.HeatSourceGeneratorLimit
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The infinitesimal generator in `ch-gaussiennes.tex` lines 475–476,
on the classical compactly supported C² test domain. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology Laplacian
noncomputable section

namespace ProSto.Gaussian

/-- For every compactly supported C² test, the right difference quotient
of the canonical Gaussian convolution action converges at each spatial
point to half its Euclidean Laplacian. -/
theorem canonical_heat_generator_limit {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun t : ℝ≥0 => ((∫ y, f (x+y) ∂multivariateGaussian 0
      ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) - f x) / (t : ℝ))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * (Δ f) x)) := by
  have htrace : (Δ f) x = sourceHeatTestLaplacian f x := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
    simp [sourceHeatTestLaplacian, iteratedFDeriv_two_apply, sourceHeatHessian]
  rw [htrace]
  simp_rw [← sourceHeatLaw_eq_multivariateGaussian]
  exact sourceHeatTestAction_generator ⟨hf, hc⟩ x

/-- The same generator is the right derivative at zero of the actual heat
expectations on the given observation spaces. -/
theorem heat_observations_generator_right_derivative {n : ℕ} {Ω : ℝ≥0 → Type*}
    [∀ t, MeasurableSpace (Ω t)] (P : (t : ℝ≥0) → Measure (Ω t))
    (Z : (t : ℝ≥0) → Ω t → EuclideanSpace ℝ (Fin n))
    (hlaw : ∀ t, HasLaw (Z t) (multivariateGaussian 0
      ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) (P t))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (x : EuclideanSpace ℝ (Fin n)) :
    HasDerivWithinAt (fun s : ℝ => ∫ ω, f (x + Z s.toNNReal ω) ∂P s.toNNReal)
      ((1 / 2 : ℝ) * (Δ f) x) (Ici 0) 0 := by
  have hmap (t : ℝ≥0) : (∫ ω, f (x + Z t ω) ∂P t) =
      ∫ y, f (x + y) ∂multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (hlaw t).integral_comp ((hf.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
  have hz : (∫ y, f (x+y) ∂multivariateGaussian 0
      (((0 : ℝ≥0) : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))) = f x := by
    rw [← sourceHeatLaw_eq_multivariateGaussian, sourceHeatLaw_zero]
    simp
  have hpos : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ≥0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (continuous_real_toNNReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.toNNReal_pos.mpr ht
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
  apply ((canonical_heat_generator_limit hf hc x).comp hpos).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, slope_def_field, sub_zero, hmap, Real.toNNReal_zero]
  rw [hz, Real.coe_toNNReal t (le_of_lt ht)]

end ProSto.Gaussian
