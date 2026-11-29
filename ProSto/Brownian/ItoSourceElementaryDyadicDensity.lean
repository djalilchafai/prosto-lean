import ProSto.Brownian.ItoSourceDyadicElementaryIdentity

/-! Actual elementary adapted density for bounded càdlàg random processes.
The sampler is identified with the finite source elementary representative
up to its deterministic terminal boundary, not merely a countable sampler. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

def itoSourceDyadicElementary {Ω : Type*} (H : ℝ≥0 → Ω → ℝ)
    (T : ℝ≥0) (m : ℕ) (r : ℝ) (ω : Ω) : ℝ :=
  itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T m)
    (fun i => H (itoSourceDyadicGrid T m i)) (2^m) r ω

lemma itoSourceDyadicElementary_ae_sample {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (m : ℕ) :
    (fun p : ℝ × Ω => itoSourceDyadicElementary H T m p.1 p.2) =ᵐ[itoSourceTimeProbability P T]
      (fun p => H (itoSourceDyadicSampleTime T m p.1) p.2) := by
  have ht : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))), r ∈ Ioo 0 (T : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (T : ℝ))] with r hr hne
    exact ⟨hr.1,lt_of_le_of_ne hr.2 hne⟩
  have hp := (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))) (ν := P)).ae ht
  filter_upwards [hp] with p hp
  exact itoSourceDyadicElementary_identity H T m hp p.2

/-- Genuine finite elementary approximation in time×probability L2,
including zero horizon and the terminal raw-value discrepancy. -/
theorem itoSource_bounded_cadlag_elementary_L2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : ℝ≥0 → Ω → ℝ) (hH : ∀ t, Measurable (H t))
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ t ω, |H t ω| ≤ C) (T : ℝ≥0) :
    Tendsto (fun m => eLpNorm (fun p : ℝ × Ω =>
      itoSourceDyadicElementary H T m p.1 p.2-H (Real.toNNReal p.1) p.2) 2
        (itoSourceTimeProbability P T)) atTop (𝓝 0) := by
  have ht := itoSource_bounded_cadlag_dyadic_L2 P H hH hc C hC hb T
  have he (m : ℕ) : eLpNorm (fun p : ℝ × Ω =>
      itoSourceDyadicElementary H T m p.1 p.2-H (Real.toNNReal p.1) p.2) 2
        (itoSourceTimeProbability P T) = eLpNorm (fun p : ℝ × Ω =>
      H (itoSourceDyadicSampleTime T m p.1) p.2-H (Real.toNNReal p.1) p.2) 2
        (itoSourceTimeProbability P T) := by
    apply eLpNorm_congr_ae
    filter_upwards [itoSourceDyadicElementary_ae_sample P H T m] with p hp
    rw [hp]
  simpa only [he] using ht

lemma itoSourceDyadic_coefficients_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (T : ℝ≥0) (m i : ℕ) : Measurable[F (itoSourceDyadicGrid T m i)]
      (H (itoSourceDyadicGrid T m i)) := hH _

lemma itoSourceDyadic_coefficients_memLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (H : ℝ≥0 → Ω → ℝ)
    (hH : ∀ t, Measurable (H t)) (C : ℝ) (hb : ∀ t ω, |H t ω| ≤ C)
    (T : ℝ≥0) (m i : ℕ) : MemLp (H (itoSourceDyadicGrid T m i)) 2 P :=
  MemLp.of_bound (hH _).aestronglyMeasurable C
    (Eventually.of_forall (fun ω => by simpa only [Real.norm_eq_abs] using hb _ ω))

end
end ProSto.Brownian
