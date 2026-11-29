import Mathlib

/-! Normalized actual real densities and the domination constant of the
von Neumann rejection exercise, exovg.tex:73–76. Densities are finite
nonnegative functions; their normalization is the actual probability-law
property, and c≥1 is a conclusion rather than an added algorithm premise. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Gaussian

def rejectionSamplerDensityLaw (f : ℝ → ℝ≥0) : Measure ℝ :=
  volume.withDensity (fun x => (f x : ℝ≥0∞))

theorem rejectionSampler_density_lintegral (f : ℝ → ℝ≥0)
    [IsProbabilityMeasure (rejectionSamplerDensityLaw f)] :
    (∫⁻ x, (f x : ℝ≥0∞)) = 1 := by
  simpa only [rejectionSamplerDensityLaw,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] using measure_univ (μ := rejectionSamplerDensityLaw f)

theorem rejectionSampler_density_integrable (f : ℝ → ℝ≥0) (hf : Measurable f)
    [IsProbabilityMeasure (rejectionSamplerDensityLaw f)] :
    Integrable (fun x => (f x : ℝ)) := by
  have hh := integrable_toReal_of_lintegral_ne_top hf.coe_nnreal_ennreal.aemeasurable
    (show (∫⁻ x, (f x : ℝ≥0∞)) ≠ ∞ by rw [rejectionSampler_density_lintegral]; norm_num)
  simpa using hh

theorem rejectionSampler_density_integral (f : ℝ → ℝ≥0) (hf : Measurable f)
    [IsProbabilityMeasure (rejectionSamplerDensityLaw f)] :
    (∫ x, (f x : ℝ)) = 1 := by
  have hh := integral_eq_lintegral_of_nonneg_ae (μ := volume)
    (f := fun x => (f x : ℝ)) (Eventually.of_forall (fun x => (f x).property))
    hf.coe_nnreal_real.aestronglyMeasurable
  rw [hh]
  simp only [ENNReal.ofReal_coe_nnreal,rejectionSampler_density_lintegral,ENNReal.toReal_one]

theorem rejectionSampler_domination_constant (f g : ℝ → ℝ≥0)
    (hf : Measurable f) (hg : Measurable g)
    [IsProbabilityMeasure (rejectionSamplerDensityLaw f)]
    [IsProbabilityMeasure (rejectionSamplerDensityLaw g)]
    (c : ℝ) (hdom : ∀ x, (f x : ℝ) ≤ c*(g x : ℝ)) : 1 ≤ c ∧ 0 < c := by
  have hh := integral_mono (rejectionSampler_density_integrable f hf)
    ((rejectionSampler_density_integrable g hg).const_mul c) hdom
  rw [integral_const_mul,rejectionSampler_density_integral f hf,
    rejectionSampler_density_integral g hg,mul_one] at hh
  exact ⟨hh,lt_of_lt_of_le zero_lt_one hh⟩

def rejectionSamplerRatio (f g : ℝ → ℝ≥0) (c y : ℝ) : ℝ :=
  if 0 < (g y : ℝ) then (f y : ℝ)/(c*(g y : ℝ)) else 0

theorem rejectionSampler_ratio_bounds (f g : ℝ → ℝ≥0) (c y : ℝ)
    (hc : 0<c) (hdom : (f y : ℝ) ≤ c*(g y : ℝ)) :
    0 ≤ rejectionSamplerRatio f g c y ∧ rejectionSamplerRatio f g c y ≤ 1 := by
  unfold rejectionSamplerRatio
  split_ifs with hg
  · exact ⟨div_nonneg (f y).property (mul_pos hc hg).le,
      (div_le_one (mul_pos hc hg)).mpr hdom⟩
  · norm_num

theorem rejectionSampler_zero_proposal_density (f g : ℝ → ℝ≥0) (c y : ℝ)
    (hdom : (f y : ℝ) ≤ c*(g y : ℝ)) (hg : g y=0) : f y=0 := by
  apply NNReal.coe_injective
  have hh : (f y : ℝ) ≤ 0 := by simpa [hg] using hdom
  exact le_antisymm hh (f y).property

end ProSto.Gaussian
