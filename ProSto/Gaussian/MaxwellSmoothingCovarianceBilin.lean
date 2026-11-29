import ProSto.Gaussian.MaxwellSmoothingCovariance
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The covariance-form identity for Maxwell's regularization

Source: `ch-gaussiennes.tex:435–440`. This module upgrades the coordinate
covariance calculation to Mathlib's continuous bilinear covariance form. It
proves the sum rule directly on scalar projections, using independence to
cancel the two cross-covariances. When the noise law is the standard Gaussian,
its covariance form is `innerSL`, yielding the exact bilinear identity
`Kε=K+ε²I` used in the characteristic-function quotient.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace

namespace ProSto.Gaussian

/-- For independent square-integrable vectors, covariance is additive under
the source sum `X+εZ`; the two cross-covariance terms are proved zero from
independence of the scalar inner-product projections. -/
theorem maxwell_covarianceBilin_add_independent
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (X Z : Ω → E) (ε : ℝ)
    (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ)
    (hXMeas : AEMeasurable X μ) (hZMeas : AEMeasurable Z μ)
    (hIndependent : X ⟂ᵢ[μ] Z) :
    ∀ u v, covarianceBilin (μ.map (fun ω => X ω + ε • Z ω)) u v =
      covarianceBilin (μ.map X) u v +
        ε ^ 2 * covarianceBilin (μ.map Z) u v := by
  have hSum : MemLp (fun ω => X ω + ε • Z ω) 2 μ :=
    hX.add (hZ.const_smul ε)
  have hMapX : MemLp id 2 (μ.map X) :=
    (memLp_map_measure_iff (measurable_id.aestronglyMeasurable) hXMeas).2 hX
  have hMapZ : MemLp id 2 (μ.map Z) :=
    (memLp_map_measure_iff (measurable_id.aestronglyMeasurable) hZMeas).2 hZ
  have hSumMeas : AEMeasurable (fun ω => X ω + ε • Z ω) μ := hSum.aemeasurable
  have hMapSum : MemLp id 2 (μ.map (fun ω => X ω + ε • Z ω)) :=
    (memLp_map_measure_iff (measurable_id.aestronglyMeasurable) hSumMeas).2 hSum
  intro u v
  rw [covarianceBilin_apply_eq_cov hMapSum]
  rw [covariance_map (by fun_prop) (by fun_prop) hSumMeas]
  rw [covarianceBilin_apply_eq_cov hMapX,
    covariance_map (by fun_prop) (by fun_prop) hXMeas]
  rw [covarianceBilin_apply_eq_cov hMapZ,
    covariance_map (by fun_prop) (by fun_prop) hZMeas]
  change cov[fun ω => ⟪u, X ω + ε • Z ω⟫_ℝ,
      fun ω => ⟪v, X ω + ε • Z ω⟫_ℝ; μ] =
    cov[fun ω => ⟪u, X ω⟫_ℝ, fun ω => ⟪v, X ω⟫_ℝ; μ] +
      ε ^ 2 * cov[fun ω => ⟪u, Z ω⟫_ℝ, fun ω => ⟪v, Z ω⟫_ℝ; μ]
  let Xu : Ω → ℝ := fun ω => ⟪u, X ω⟫_ℝ
  let Zu : Ω → ℝ := fun ω => ⟪u, Z ω⟫_ℝ
  let Xv : Ω → ℝ := fun ω => ⟪v, X ω⟫_ℝ
  let Zv : Ω → ℝ := fun ω => ⟪v, Z ω⟫_ℝ
  have hXu : MemLp Xu 2 μ := by
    simpa [Xu, innerSL_apply_apply] using hX.continuousLinearMap_comp (innerSL ℝ u)
  have hZu : MemLp Zu 2 μ := by
    simpa [Zu, innerSL_apply_apply] using hZ.continuousLinearMap_comp (innerSL ℝ u)
  have hXv : MemLp Xv 2 μ := by
    simpa [Xv, innerSL_apply_apply] using hX.continuousLinearMap_comp (innerSL ℝ v)
  have hZv : MemLp Zv 2 μ := by
    simpa [Zv, innerSL_apply_apply] using hZ.continuousLinearMap_comp (innerSL ℝ v)
  have hEZu : MemLp (fun ω => ε • Zu ω) 2 μ := hZu.const_smul ε
  have hEZv : MemLp (fun ω => ε • Zv ω) 2 μ := hZv.const_smul ε
  have hCross₁ : cov[Xu, Zv; μ] = 0 := by
    have hInd := hIndependent.comp (innerSL ℝ u).measurable (innerSL ℝ v).measurable
    change Xu ⟂ᵢ[μ] Zv at hInd
    exact hInd.covariance_eq_zero hXu hZv
  have hCross₂ : cov[Zu, Xv; μ] = 0 := by
    have hInd := hIndependent.symm.comp
      (innerSL ℝ u).measurable (innerSL ℝ v).measurable
    change Zu ⟂ᵢ[μ] Xv at hInd
    exact hInd.covariance_eq_zero hZu hXv
  have hCross₃ : cov[Xu, fun ω => ε • Zv ω; μ] = 0 := by
    change cov[Xu, ε • Zv; μ] = 0
    rw [covariance_smul_right, hCross₁]
    simp
  have hCross₄ : cov[fun ω => ε • Zu ω, Xv; μ] = 0 := by
    change cov[ε • Zu, Xv; μ] = 0
    rw [covariance_smul_left, hCross₂]
    simp
  have hScale : cov[fun ω => ε • Zu ω, fun ω => ε • Zv ω; μ] =
      ε ^ 2 * cov[Zu, Zv; μ] := by
    change cov[ε • Zu, ε • Zv; μ] = _
    rw [covariance_smul_left, covariance_smul_right]
    ring
  have hExpansion :
      cov[Xu + (fun ω => ε • Zu ω), Xv + (fun ω => ε • Zv ω); μ] =
        cov[Xu, Xv; μ] + ε ^ 2 * cov[Zu, Zv; μ] := by
    rw [covariance_add_right (hXu.add hEZu) hXv hEZv,
      covariance_add_left hXu hEZu hXv,
      covariance_add_left hXu hEZu hEZv,
      hCross₃, hCross₄, hScale]
    ring
  have hInnerU : (fun ω => ⟪u, X ω + ε • Z ω⟫_ℝ) =
      Xu + (fun ω => ε • Zu ω) := by
    funext ω
    simp [Xu, Zu, inner_add_right, inner_smul_right]
  have hInnerV : (fun ω => ⟪v, X ω + ε • Z ω⟫_ℝ) =
      Xv + (fun ω => ε • Zv ω) := by
    funext ω
    simp [Xv, Zv, inner_add_right, inner_smul_right]
  rw [hInnerU, hInnerV]
  exact hExpansion

/-- If the smoothing noise has standard-Gaussian law, its covariance form is
`innerSL`, so the preceding sum rule is exactly the covariance identity
`Kε=K+ε²I` in the source. -/
theorem maxwell_smoothing_covarianceBilin_eq_noise_identity
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    [FiniteDimensional ℝ E]
    (X Z Xε : Ω → E) (ε : ℝ)
    (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ)
    (hXMeas : AEMeasurable X μ) (hZMeas : AEMeasurable Z μ)
    (hIndependent : X ⟂ᵢ[μ] Z)
    (hNoiseStandard : μ.map Z = stdGaussian E)
    (hSmooth : ∀ ω, Xε ω = X ω + ε • Z ω) :
    ∀ u v, covarianceBilin (μ.map Xε) u v =
      covarianceBilin (μ.map X) u v + ε ^ 2 * ⟪u, v⟫_ℝ := by
  have hFunction : Xε = fun ω => X ω + ε • Z ω := funext hSmooth
  have hNoiseCov : covarianceBilin (μ.map Z) = innerSL ℝ := by
    rw [hNoiseStandard]
    exact covarianceBilin_stdGaussian
  intro u v
  rw [hFunction]
  rw [maxwell_covarianceBilin_add_independent X Z ε hX hZ hXMeas hZMeas
    hIndependent u v]
  rw [hNoiseCov]
  rw [innerSL_apply_apply]

end ProSto.Gaussian
