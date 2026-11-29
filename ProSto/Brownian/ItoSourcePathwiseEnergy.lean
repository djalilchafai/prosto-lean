import ProSto.Brownian.ItoSourceExpectedEnergy
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Bounded

/-! Every actual càdlàg real path has finite square energy on compact
horizons. This is a pathwise statement and does not imply finite expected
energy or an L2 martingale for its integral. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma itoSource_cadlag_measurable (f : ℝ≥0 → ℝ) (hf : IsCadlag f) : Measurable f := by
  have hm : Measurable (fun p : ℝ≥0 × Unit => f p.1) :=
    itoSource_rightContinuous_joint_measurable (fun t (_ : Unit) => f t)
      (fun _ => measurable_const) (fun _ => hf.isRightContinuous) id measurable_id
  exact hm.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ≥0 => ())))

lemma itoSource_cadlag_square_integrableOn (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    IntegrableOn (fun r : ℝ => (f (Real.toNNReal r))^2) (Ioc 0 (T : ℝ)) volume := by
  obtain ⟨C,hC,hbound⟩ := (isBounded_image_of_isCadlag_of_isCompact hf
    (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T))).exists_pos_norm_le
  have hm := ((itoSource_cadlag_measurable f hf).comp measurable_real_toNNReal).pow_const 2
  have hi : IntegrableOn (fun _ : ℝ => C^2) (Ioc 0 (T : ℝ)) volume :=
    integrableOn_const (μ := (volume : Measure ℝ)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  apply Integrable.mono' hi hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hmem : Real.toNNReal r ∈ Icc (0 : ℝ≥0) T :=
    ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  have hb : ‖f (Real.toNNReal r)‖ ≤ C := hbound _ ⟨Real.toNNReal r,hmem,rfl⟩
  rw [norm_pow]
  exact (sq_le_sq₀ (norm_nonneg _) hC.le).mpr hb

def itoSourcePathwiseEnergy {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ r in Ioc 0 (T : ℝ), ENNReal.ofReal ((H (Real.toNNReal r) ω)^2)

lemma itoSource_cadlag_pathwiseEnergy_finite (f : ℝ≥0 → ℝ) (hf : IsCadlag f) (T : ℝ≥0) :
    (∫⁻ r in Ioc 0 (T : ℝ), ENNReal.ofReal ((f (Real.toNNReal r))^2)) < ∞ :=
  (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).mp
    (itoSource_cadlag_square_integrableOn f hf T).hasFiniteIntegral

/-- The actual source path hypothesis yields simultaneous local pathwise
energy finiteness. No per-time moments or expected-energy premise. -/
theorem itoSource_cadlag_locally_pathwiseEnergy_finite
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, itoSourcePathwiseEnergy H T ω < ∞ := by
  filter_upwards [hc] with ω hω
  exact fun T => itoSource_cadlag_pathwiseEnergy_finite _ hω T

end
end ProSto.Brownian
