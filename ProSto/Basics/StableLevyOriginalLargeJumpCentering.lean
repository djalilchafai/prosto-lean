import ProSto.Basics.StableLevyOriginalLargeJumpDefinitions
import ProSto.Basics.StableLevyRareJumpMarkLaw
import ProSto.Basics.StableLevyLargeJumpExponent
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! The actual bounded large-jump compensation and its limiting drift.
The finite-measure normalization includes zero mass and row zero. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace ProSto.Basics

def stableLevyContinuousTruncationTest : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup stableLevyContinuousTruncation
    stableLevyContinuousTruncation_continuous 1
    (fun x => by simpa only [Real.norm_eq_abs] using stableLevyContinuousTruncation_abs_le_one x)

theorem stableLevy_finite_integral_normalize_real (Q : FiniteMeasure ℝ) (f : ℝ → ℝ) :
    (∫ x,f x ∂(Q : Measure ℝ)) = (Q.mass : ℝ)*(∫ x,f x ∂(Q.normalize : Measure ℝ)) := by
  have he := congrArg (fun M : FiniteMeasure ℝ => (M : Measure ℝ)) Q.self_eq_mass_smul_normalize
  rw [FiniteMeasure.toMeasure_smul] at he
  change (Q : Measure ℝ) = Q.mass • (Q.normalize : Measure ℝ) at he
  rw [he,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul]

theorem stableLevyOriginalLargeMean_restricted_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) :
    (n : ℝ)*stableLevyOriginalLargeMean μ a ε n =
      ∫ x,stableLevyContinuousTruncation x ∂(stableDomainRestrictedJumpFiniteMeasure μ a ε n : Measure ℝ) := by
  have hS : MeasurableSet {x : ℝ | ε < |x|} := by measurability
  have hi : Measurable ({x : ℝ | ε < |x|}.indicator stableLevyContinuousTruncation) :=
    stableLevyContinuousTruncation_continuous.measurable.indicator hS
  have hscalar : n • μ.map (fun x => x/a n) = (n : ℝ≥0∞) • μ.map (fun x => x/a n) := by
    ext s hs
    simp only [Measure.smul_apply,nsmul_eq_mul,smul_eq_mul]
  change _ = ∫ x,stableLevyContinuousTruncation x ∂(stableDomainScaledJumpMeasure μ a n).restrict {x : ℝ | ε < |x|}
  rw [← integral_indicator hS,stableDomainScaledJumpMeasure,hscalar,integral_smul_measure,
    ENNReal.toReal_natCast,smul_eq_mul,integral_map (φ := fun x : ℝ => x/a n)
      (by fun_prop : Measurable (fun x : ℝ => x/a n)).aemeasurable hi.aestronglyMeasurable]
  congr 1

theorem stableLevyOriginalLargeMean_scaled_limit (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => (n : ℝ)*stableLevyOriginalLargeMean μ a ε n) atTop
      (𝓝 (stableLevyLargeJumpRate α ε*stableLevyLargeJumpDrift α p ε)) := by
  have hw := stableDomain_restricted_jump_weak_limit μ h a ha ε hε
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw stableLevyContinuousTruncationTest
  have hm : Tendsto (fun n => ((stableDomainRestrictedJumpFiniteMeasure μ a ε n).mass : ℝ))
      atTop (𝓝 (ε^(-α))) := by
    simp_rw [stableDomainRestrictedJumpFiniteMeasure_mass μ a ε _ (ha.positive _)]
    exact stableDomain_scaled_tail_limit μ h a ha ε hε
  have hh := hm.mul ht
  simp_rw [stableLevyOriginalLargeMean_restricted_integral,
    stableLevy_finite_integral_normalize_real]
  exact hh

end ProSto.Basics
