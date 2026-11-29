import ProSto.Brownian.SourceWienerOrderedStepDensity
import ProSto.Brownian.WienerIntegralFullSourceTheorem

/-! The individual completion, polarization and range steps in the original
construction of the deterministic Wiener integral. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)

theorem source_wiener_ordered_unique_extension :
    let I := sourceWienerIntegralToGaussianSpan P B hB
    Isometry (fun f : sourceWienerOrderedSteps => I f.val) ∧
      UniformContinuous (fun f : sourceWienerOrderedSteps => I f.val) ∧
      ∃! J : SourceWienerHilbert → sourceWienerGaussianSpan P B hB,
        Continuous J ∧ Set.EqOn J I sourceWienerOrderedSteps := by
  let I := sourceWienerIntegralToGaussianSpan P B hB
  have hiso : Isometry (fun f : sourceWienerOrderedSteps => I f.val) :=
    I.isometry.comp isometry_subtype_coe
  refine ⟨hiso, hiso.uniformContinuous, I, ⟨I.continuous, fun _ _ => rfl⟩, ?_⟩
  rintro J ⟨hc,he⟩
  exact funext fun f => he.closure hc I.continuous (source_wiener_ordered_steps_dense f)

theorem source_wiener_cauchy_approximation (f : SourceWienerHilbert)
    (a : ℕ → sourceWienerOrderedSteps) (hf : Tendsto (fun n => (a n).val) atTop (𝓝 f)) :
    let I := sourceWienerIntegralToGaussianSpan P B hB
    CompleteSpace (sourceWienerGaussianSpan P B hB) ∧
    (∀ m n, ‖(a n).val - (a m).val‖ = ‖I (a n).val - I (a m).val‖) ∧
    Tendsto (fun x : ℕ × ℕ => ‖I (a x.1).val - I (a x.2).val‖) atTop (𝓝 0) ∧
    Tendsto (fun n => I (a n).val) atTop (𝓝 (I f)) ∧
    ∀ b : ℕ → sourceWienerOrderedSteps, Tendsto (fun n => (b n).val) atTop (𝓝 f) →
      Tendsto (fun n => I (b n).val) atTop (𝓝 (I f)) := by
  let I := sourceWienerIntegralToGaussianSpan P B hB
  have ha : Tendsto (fun n => I (a n).val) atTop (𝓝 (I f)) := I.continuous.continuousAt.tendsto.comp hf
  refine ⟨(Submodule.isClosed_topologicalClosure _).completeSpace_coe,
    fun m n => ?_, ?_, ha, fun b hb => I.continuous.continuousAt.tendsto.comp hb⟩
  · rw [← I.map_sub, I.norm_map]
  · simpa only [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.mp ha.cauchySeq

theorem source_wiener_polarization_integrals (f g : SourceWienerHilbert) :
    let X := sourceWienerVariable P B hB
    ‖f‖^2 = (∫ ω, (X f ω)^2 ∂P) ∧
    (∫ t in Ici (0 : ℝ), f t*g t) =
      (1/4 : ℝ) * ∫ t in Ici (0 : ℝ), (f t+g t)^2 - (f t-g t)^2 ∧
    ((1/4 : ℝ) * ∫ t in Ici (0 : ℝ), (f t+g t)^2 - (f t-g t)^2) =
      (1/4 : ℝ) * ∫ ω, (X (f+g) ω)^2 - (X (f-g) ω)^2 ∂P ∧
    ((1/4 : ℝ) * ∫ ω, (X (f+g) ω)^2 - (X (f-g) ω)^2 ∂P) =
      ∫ ω, X f ω * X g ω ∂P := by
  let I := sourceWienerIntegral P B hB
  let X := sourceWienerVariable P B hB
  have hh : (∫ t in Ici (0 : ℝ), f t*g t) = (∫ ω, X f ω*X g ω ∂P) :=
    (sourceWienerHilbert_inner_integral f g).symm.trans (sourceWienerIntegral_product_integral P B hB f g).symm
  have ht : (∫ t in Ici (0 : ℝ), (f t+g t)^2 - (f t-g t)^2) =
      4 * ∫ t in Ici (0 : ℝ), f t*g t := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    ring
  have hsum : X (f+g) =ᵐ[P] fun ω => X f ω + X g ω := by
    change (I (f+g) : Ω → ℝ) =ᵐ[P] _
    rw [map_add]
    exact Lp.coeFn_add _ _
  have hsub : X (f-g) =ᵐ[P] fun ω => X f ω - X g ω := by
    change (I (f-g) : Ω → ℝ) =ᵐ[P] _
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  have hω : (∫ ω, (X (f+g) ω)^2 - (X (f-g) ω)^2 ∂P) = 4 * ∫ ω, X f ω * X g ω ∂P := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hsum,hsub] with ω hs hd
    rw [hs,hd]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [sq, real_inner_self_eq_norm_sq] using (sourceWienerIntegral_product_integral P B hB f f).symm
  · rw [ht]
    ring
  · change _ = (1/4 : ℝ) * ∫ ω, (X (f+g) ω)^2 - (X (f-g) ω)^2 ∂P
    rw [ht, hω, hh]
  · change (1/4 : ℝ) * _ = ∫ ω, X f ω * X g ω ∂P
    rw [hω]
    ring

theorem source_wiener_closed_range_and_generators :
    let I := sourceWienerIntegral P B hB
    IsClosed (Set.range I) ∧ (∀ t, I (sourceWienerTimeVector t) = sourceWienerBrownianLp P B hB t) ∧
    I.toLinearMap.range = sourceWienerGaussianSpan P B hB ∧
    Function.Bijective (sourceWienerIntegralToGaussianSpan P B hB) :=
  ⟨(sourceWienerIntegral P B hB).isometry.isClosedEmbedding.isClosed_range, sourceWienerIntegral_time P B hB,
    sourceWienerIntegral_range P B hB, (sourceWienerIntegralToGaussianSpan P B hB).injective,
    sourceWienerIntegralToGaussianSpan_surjective P B hB⟩

theorem source_wiener_closed_span_gaussian_limit (g : sourceWienerGaussianSpan P B hB) :
    ∃ a : ℕ → SourceWienerStepCoefficients,
      (∀ n, HasGaussianLaw (sourceWienerStepIntegralRaw P B hB (a n)) P ∧
        (∫ ω, sourceWienerStepIntegralRaw P B hB (a n) ω ∂P) = 0) ∧
      Tendsto (fun n => sourceWienerStepIntegralRaw P B hB (a n)) atTop (𝓝 g.val) ∧
      HasLaw (fun ω => g.val ω) (gaussianReal 0 (‖g‖₊^2)) P := by
  let f := (sourceWienerIntegralEquiv P B hB).symm g
  have he : sourceWienerIntegral P B hB f = g.val :=
    congrArg Subtype.val ((sourceWienerIntegralEquiv P B hB).apply_symm_apply g)
  obtain ⟨a,ha⟩ := sourceWienerStep_approximation_exists f
  refine ⟨a, fun n => ⟨sourceWienerStepIntegralRaw_gaussian P B hB (a n),
    sourceWienerStepIntegralRaw_integral P B hB (a n)⟩, ?_, ?_⟩
  · exact he ▸ sourceWienerIntegral_tendsto_of_step_approximation P B hB f a ha
  · have hl := sourceWienerVariable_law P B hB f
    have hn : ‖f‖₊ = ‖g‖₊ := (sourceWienerIntegralEquiv P B hB).symm.nnnorm_map g
    simpa only [sourceWienerVariable, he, hn] using hl

/-- The archived observation that the completed isometry is continuous. -/
theorem source_wiener_completed_isometry_continuous :
    Isometry (sourceWienerIntegralToGaussianSpan P B hB) ∧
      Continuous (sourceWienerIntegralToGaussianSpan P B hB) :=
  ⟨(sourceWienerIntegralToGaussianSpan P B hB).isometry,
    (sourceWienerIntegralToGaussianSpan P B hB).isometry.continuous⟩

end ProSto.Brownian
