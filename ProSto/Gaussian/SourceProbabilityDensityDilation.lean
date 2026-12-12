import ProSto.Gaussian.AffineDensityChangeOfVariables
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Positive dilation of any probability density in Euclidean dimension d
and the normalized one-dimensional Gaussian formula, French lines 118–124. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Gaussian

private theorem map_density_dilation {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (hf : Measurable f) (σ : ℝ) (hσ : 0 < σ) :
    (volume.withDensity f).map (fun x => σ • x) =
      volume.withDensity (fun x => ENNReal.ofReal (σ⁻¹ ^ d) * f (σ⁻¹ • x)) := by
  let c := ENNReal.ofReal (σ⁻¹ ^ d)
  let g := fun x : EuclideanSpace ℝ (Fin d) => f (σ⁻¹ • x)
  have hg : Measurable g := hf.comp (measurable_const_smul _)
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))).map (fun x => σ • x) = c • volume := by
    simpa [c, abs_of_pos (inv_pos.mpr (pow_pos hσ d))] using
      Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) hσ.ne'
  ext s hs
  rw [Measure.map_apply (measurable_const_smul σ) hs, withDensity_apply f (hs.preimage (measurable_const_smul σ))]
  change _ = (volume.withDensity (c • g)) s
  rw [withDensity_smul c hg, ← withDensity_smul_measure, ← hvol, withDensity_apply _ hs,
    setLIntegral_map hs hg (measurable_const_smul σ)]
  simp [g,smul_smul,hσ.ne']

/-- The scaled density is normalized for every positive scale. The law of
the original scaled random vector uses the inverse scale, with the full
dimension-dependent Jacobian. -/
theorem source_probability_density_positive_dilation {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (hf : Measurable f) (hp : IsProbabilityMeasure (volume.withDensity f))
    (α : ℝ) (hα : 0 < α) :
    IsProbabilityMeasure (volume.withDensity (fun x => ENNReal.ofReal (α^d) * f (α • x))) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → EuclideanSpace ℝ (Fin d)),
      HasLaw Z (volume.withDensity f) P → ∀ σ : ℝ, 0 < σ →
      HasLaw (fun ω => σ • Z ω)
        (volume.withDensity (fun x => ENNReal.ofReal (σ⁻¹ ^ d) * f (σ⁻¹ • x))) P := by
  constructor
  · have h := map_density_dilation f hf α⁻¹ (inv_pos.mpr hα)
    simp only [inv_inv] at h
    rw [← h]
    infer_instance
  · intro Ω _ P Z hZ σ hσ
    have h : HasLaw (fun x : EuclideanSpace ℝ (Fin d) => σ • x)
        (volume.withDensity (fun x => ENNReal.ofReal (σ⁻¹ ^ d) * f (σ⁻¹ • x))) (volume.withDensity f) :=
      ⟨(measurable_const_smul _).aemeasurable,map_density_dilation f hf σ hσ⟩
    exact h.fun_comp hZ

/-- The scalar normal density used at the end of the footnote. -/
theorem source_density_standard_gaussian :
    gaussianReal 0 1 = volume.withDensity (fun x : ℝ => ENNReal.ofReal
      ((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-x^2 / 2))) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  refine congrArg (volume.withDensity ·) ?_
  funext x
  rw [gaussianPDF]
  refine congrArg ENNReal.ofReal ?_
  simp [gaussianPDFReal_def]

end ProSto.Gaussian
