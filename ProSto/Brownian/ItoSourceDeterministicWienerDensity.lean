import ProSto.Brownian.ItoSourceDeterministicDyadicWiener

/-! Derived deterministic Wiener-Hilbert approximation by the very same
clipped dyadic elementary integrands used for the random Itô construction.
The bridge is the actual probability-product law, not a supplied density or
normalization contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma sourceItoDeterministicProductNorm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : ℝ → ℝ) (hf : Measurable f) (T : ℝ≥0) :
    eLpNorm (fun p : ℝ × Ω => f p.1) 2 (itoSourceTimeProbability P T)=
      eLpNorm f 2 ((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))) := by
  have hh := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) hf.aestronglyMeasurable
    (measurePreserving_fst (μ := (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))) (ν := P))
  convert hh using 1 <;> rfl

def sourceItoDeterministicDyadicCoefficient (h : ℝ≥0 → ℝ) (T : ℝ≥0) (m n i : ℕ) : ℝ :=
  itoSourceClip (n : ℝ≥0) (h (itoSourceDyadicGrid T m i))

/-- Both actual approximation norms are derived from the source càdlàg
input. Keeping the second conclusion exposes the common original-space
Itô approximating sums used in the eventual identification. -/
theorem sourceItoDeterministicWiener_approximation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (h : ℝ≥0 → ℝ) (hc : IsCadlag h) (T : ℝ≥0) :
    ∃ q : ℕ → ℕ,
      Tendsto (fun n => sourceItoDeterministicTimeVector
        (sourceItoDeterministicDyadicStep T (q n) (sourceItoDeterministicDyadicCoefficient h T (q n) n))
        (sourceItoDeterministicDyadicStep_cadlag T (q n) (sourceItoDeterministicDyadicCoefficient h T (q n) n)) T)
          atTop (𝓝 (sourceItoDeterministicTimeVector h hc T)) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun p : ℝ × Ω =>
        itoSourceDyadicElementary (itoSourceClippedProcess (sourceItoDeterministicProcess h) (n : ℝ≥0))
          T (q n) p.1 p.2-sourceItoDeterministicProcess h (Real.toNNReal p.1) p.2) 2
            (itoSourceTimeProbability P T)) atTop (𝓝 0) := by
  obtain ⟨q,hq⟩ := itoSource_finite_energy_elementary_density P F (sourceItoDeterministicProcess h)
    (sourceItoDeterministicProcess_adapted F h) (sourceItoDeterministicProcess_cadlag P h hc) T
      (sourceItoDeterministicProcess_finite_energy P h hc T)
  refine ⟨q,?_,hq⟩
  apply tendsto_iff_edist_tendsto_0.mpr
  have he (n : ℕ) : edist (sourceItoDeterministicTimeVector
      (sourceItoDeterministicDyadicStep T (q n) (sourceItoDeterministicDyadicCoefficient h T (q n) n))
      (sourceItoDeterministicDyadicStep_cadlag T (q n) (sourceItoDeterministicDyadicCoefficient h T (q n) n)) T)
      (sourceItoDeterministicTimeVector h hc T)=eLpNorm (fun p : ℝ × Ω =>
        itoSourceDyadicElementary (itoSourceClippedProcess (sourceItoDeterministicProcess h) (n : ℝ≥0))
          T (q n) p.1 p.2-sourceItoDeterministicProcess h (Real.toNNReal p.1) p.2) 2
            (itoSourceTimeProbability P T) := by
    rw [sourceItoDeterministicTimeVector_edist]
    have hm : Measurable (fun r : ℝ =>
        sourceItoDeterministicDyadicStep T (q n) (sourceItoDeterministicDyadicCoefficient h T (q n) n)
          (Real.toNNReal r)-h (Real.toNNReal r)) :=
      ((itoSource_cadlag_measurable _ (sourceItoDeterministicDyadicStep_cadlag T (q n) _)).comp
        measurable_real_toNNReal).sub ((itoSource_cadlag_measurable h hc).comp measurable_real_toNNReal)
    rw [← sourceItoDeterministicProductNorm P _ hm T]
    apply eLpNorm_congr_ae
    have ht := (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))) (ν := P)).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ht] with p hp
    simp only [sourceItoDeterministicDyadicStep,sourceItoDeterministicDyadicCoefficient,
      itoSourceDyadicElementary,itoSourceElementaryCadlagIntegrand,itoSourceClippedProcess,
      sourceItoDeterministicProcess,Real.coe_toNNReal p.1 hp.1.le]
  simpa only [he] using hq

end
end ProSto.Brownian
