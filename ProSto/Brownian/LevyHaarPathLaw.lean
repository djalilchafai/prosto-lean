import ProSto.Brownian.LevyHaarLimitLaw
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! Equality of the law of the original Haar series with the restriction of
Brownian motion to the unit interval. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section

namespace ProSto.Brownian

private theorem centered_gaussian_finite_laws {T Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {X : T → Ω → ℝ} {Y : T → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y Q)
    (mX : ∀ i, P[X i] = 0) (mY : ∀ i, Q[Y i] = 0)
    (hcov : ∀ i j, covariance (X i) (X j) P = covariance (Y i) (Y j) Q) (I : Finset T) :
    P.map (fun ω => I.restrict (X · ω)) = Q.map (fun ω => I.restrict (Y · ω)) := by
  have hx : AEMeasurable (fun ω => I.restrict (X · ω)) P := .of_eval fun _ => hX.aemeasurable _
  have hy : AEMeasurable (fun ω => I.restrict (Y · ω)) Q := .of_eval fun _ => hY.aemeasurable _
  apply (MeasurableEquiv.toLp 2 (_ → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  have := (hX.hasGaussianLaw I).isGaussian_map
  have := (hY.hasGaussianLaw I).isGaussian_map
  apply IsGaussian.ext
  · rw [integral_map,integral_map,integral_map,integral_map]
    · simp only [id_eq]
      rw [ContinuousLinearEquiv.integral_comp_comm,ContinuousLinearEquiv.integral_comp_comm]
      congr 1
      ext i
      rw [eval_integral,eval_integral]
      · exact (mX i).trans (mY i).symm
      · exact fun _ => (hY.hasGaussianLaw_eval _).integrable
      · exact fun _ => (hX.hasGaussianLaw_eval _).integrable
    all_goals first | exact hx | exact hy | fun_prop
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x => ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [PiLp.coe_symm_continuousLinearEquiv, covarianceBilin_apply_pi, covarianceBilin_apply_pi]
    · congrm ∑ i, ∑ j, _ * ?_
      rw [covariance_map, covariance_map]
      · exact hcov i j
      all_goals first | exact hx | exact hy | exact Measurable.aestronglyMeasurable (by fun_prop)
    · exact fun i => ((hY.hasGaussianLaw I).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two
    · exact fun i => ((hX.hasGaussianLaw I).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two

/-- On cylinder events at arbitrary unit-interval times, the actual infinite series
has precisely the law of any Brownian motion, even on a different probability space. -/
theorem levy_haar_limit_path_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (X n))
    (hX : ∀ n, HasLaw (X n) (gaussianReal 0 1) P) (hi : iIndepFun X P)
    (B : ℝ≥0 → Ω' → ℝ) (hB : IsPreBrownianReal B Q) (hmB : ∀ t, Measurable (B t)) :
    IdentDistrib (fun ω (t : unitInterval) => levyHaarLimit X t ω)
      (fun ω (t : unitInterval) => B ⟨t,t.2.1⟩ ω) P Q := by
  let e := fun t : unitInterval => (⟨t,t.2.1⟩ : ℝ≥0)
  obtain ⟨g,m,c,-,-⟩ := levy_haar_limit_brownian_characterization P X hm hX hi
  have hmA (t : unitInterval) : Measurable (levyHaarLimit X t) := by
    unfold levyHaarLimit levyDyadicLevel
    fun_prop
  have hA : Measurable (fun ω (t : unitInterval) => levyHaarLimit X t ω) := .of_eval hmA
  have hC : Measurable (fun ω (t : unitInterval) => B (e t) ω) := .of_eval fun t => hmB _
  refine ⟨hA.aemeasurable,hC.aemeasurable,?_⟩
  have hf (I : Finset unitInterval) := centered_gaussian_finite_laws g (hB.isGaussianProcess.comp_right e)
    m (fun t => hB.integral_eval (e t)) (fun i j => (c i j).trans (hB.covariance_eval (e i) (e j)).symm) I
  have h := isProjectiveLimit_map (P := P) hA.aemeasurable
  simp_rw [hf] at h
  exact h.unique (isProjectiveLimit_map hC.aemeasurable)

/-- The finite tent sums on the canonical iid-normal space converge uniformly
to a continuous random path with Brownian law on the unit interval. -/
theorem levy_haar_canonical_uniform_brownian {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (B : ℝ≥0 → Ω → ℝ)
    (hB : IsPreBrownianReal B Q) (hmB : ∀ t, Measurable (B t)) :
    let X := fun k (ω : PreBrownianNormalSample) => ω k
    (∀ᵐ ω ∂preBrownianNormalProduct,
      TendstoUniformly (fun N (t : unitInterval) => (t : ℝ) * ω 0 +
        ∑ j ∈ Finset.range N, levyDyadicLevel ω j t) (fun t => levyHaarLimit X t ω) atTop ∧
      Continuous (fun t => levyHaarLimit X t ω)) ∧
    IdentDistrib (fun ω (t : unitInterval) => levyHaarLimit X t ω)
      (fun ω (t : unitInterval) => B ⟨t,t.2.1⟩ ω) preBrownianNormalProduct Q := by
  dsimp only
  refine ⟨?_,levy_haar_limit_path_law preBrownianNormalProduct Q _ (fun k => measurable_pi_apply k)
    preBrownianNormalProduct_law preBrownianNormalProduct_independent B hB hmB⟩
  filter_upwards [levy_product_series_uniform.2.2] with ω hω
  exact ⟨hω.1.comp (fun t : unitInterval => (t : ℝ)),hω.2.comp continuous_subtype_val⟩

end ProSto.Brownian
