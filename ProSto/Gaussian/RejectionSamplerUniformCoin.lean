import ProSto.Gaussian.RejectionSamplerDensity

/-! The actual independent uniform coin used in a proposal trial. Its strict
threshold probability is derived from restricted Lebesgue measure, including
threshold0 and threshold1. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Gaussian

def rejectionSamplerUniformLaw : Measure ℝ := volume.restrict (Icc 0 1)

instance rejectionSamplerUniformLaw_probability : IsProbabilityMeasure rejectionSamplerUniformLaw := by
  constructor
  simp [rejectionSamplerUniformLaw,Real.volume_Icc]

theorem rejectionSampler_uniform_threshold (r : ℝ) (hr : 0≤r) (hr1 : r≤1) :
    rejectionSamplerUniformLaw (Iio r) = ENNReal.ofReal r := by
  rw [rejectionSamplerUniformLaw,Measure.restrict_apply measurableSet_Iio]
  have he : Iio r ∩ Icc (0:ℝ) 1 = Ico 0 r := by
    ext x
    simp only [mem_inter_iff,mem_Iio,mem_Icc,mem_Ico]
    constructor
    · rintro ⟨hx,hl,hu⟩
      exact ⟨hl,hx⟩
    · rintro ⟨hl,hu⟩
      exact ⟨hu,hl,(le_of_lt hu).trans hr1⟩
  rw [he,Real.volume_Ico,sub_zero]

def rejectionSamplerAccept (f g : ℝ → ℝ≥0) (c : ℝ) (z : ℝ×ℝ) : Prop :=
  0 < (g z.1 : ℝ) ∧ z.2 < rejectionSamplerRatio f g c z.1

theorem rejectionSampler_ratio_measurable (f g : ℝ → ℝ≥0)
    (hf : Measurable f) (hg : Measurable g) (c : ℝ) :
    Measurable (rejectionSamplerRatio f g c) := by
  unfold rejectionSamplerRatio
  exact Measurable.ite (measurableSet_lt measurable_const hg.coe_nnreal_real)
    (hf.coe_nnreal_real.div (measurable_const.mul hg.coe_nnreal_real)) measurable_const

theorem rejectionSampler_accept_measurable (f g : ℝ → ℝ≥0)
    (hf : Measurable f) (hg : Measurable g) (c : ℝ) :
    MeasurableSet {z : ℝ×ℝ | rejectionSamplerAccept f g c z} := by
  simp only [rejectionSamplerAccept, ofPred_and]
  exact (measurableSet_lt measurable_const (hg.coe_nnreal_real.comp measurable_fst)).inter
    (measurableSet_lt measurable_snd ((rejectionSampler_ratio_measurable f g hf hg c).comp measurable_fst))

theorem rejectionSampler_reject_zero_density (f g : ℝ → ℝ≥0) (c : ℝ) (y u : ℝ)
    (hg : g y=0) : ¬rejectionSamplerAccept f g c (y,u) := by
  simp [rejectionSamplerAccept,hg]

end ProSto.Gaussian
