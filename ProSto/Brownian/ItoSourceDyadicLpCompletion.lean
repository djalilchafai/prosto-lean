import ProSto.Brownian.ItoSourceDyadicLpElements

/-! Derived finite-horizon L2 completion. Source inputs give an actual
sequence of finite adapted elements; the derived distance identity makes
their original-space stochastic sums Cauchy. No target stochastic-integral
existence, convergence, or isometry is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

lemma itoSourceDyadicIntegral_cauchy
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d) {T : ℝ≥0}
    (a : ℕ → ItoSourceDyadicElement P F T) (h : CauchySeq (fun n => (a n).timeLp)) :
    CauchySeq (fun n => (a n).integralLp hB j) := by
  rw [EMetric.cauchySeq_iff] at h ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [ItoSourceDyadicElement.integralLp_edist]
  exact hN m hm n hn

theorem itoSourceDyadicIntegral_exists_limit
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d) {T : ℝ≥0}
    (a : ℕ → ItoSourceDyadicElement P F T) (L : Lp ℝ 2 (itoSourceTimeProbability P T))
    (h : Tendsto (fun n => (a n).timeLp) atTop (𝓝 L)) :
    ∃ I : Lp ℝ 2 P, Tendsto (fun n => (a n).integralLp hB j) atTop (𝓝 I) :=
  cauchySeq_tendsto_of_complete (itoSourceDyadicIntegral_cauchy hB j a h.cauchySeq)

/-- Actual finite-expected-energy source inputs yield elementary L2 classes
converging to the original time×probability class. -/
theorem itoSource_finite_energy_dyadic_Lp_approximation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0)
    (hE : itoSourceExpectedEnergy P H T < ∞) :
    ∃ a : ℕ → ItoSourceDyadicElement P F T,
      ∃ L : Lp ℝ 2 (itoSourceTimeProbability P T),
        (L : ℝ × Ω → ℝ) =ᵐ[itoSourceTimeProbability P T]
          (fun p => H (Real.toNNReal p.1) p.2) ∧
        Tendsto (fun n => (a n).timeLp) atTop (𝓝 L) := by
  classical
  obtain ⟨q,hq⟩ := itoSource_finite_energy_elementary_density P F H hH hc T hE
  have hL := (itoSourceExpectedEnergy_iff_memLp P H
    (fun t => (hH t).mono (F.le t) le_rfl) hc T).mp hE
  let L := hL.toLp (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2)
  let a (n : ℕ) : ItoSourceDyadicElement P F T := {
    level := q n
    coefficient := fun i => itoSourceClippedProcess H (n : ℝ≥0) (itoSourceDyadicGrid T (q n) i)
    measurable := fun i => itoSourceClippedProcess_adapted F H hH (n : ℝ≥0) _
    memLp := fun i => itoSourceDyadic_coefficients_memLp P (itoSourceClippedProcess H (n : ℝ≥0))
      (fun t => ((itoSourceClippedProcess_adapted F H hH (n : ℝ≥0)) t).mono (F.le t) le_rfl)
      n (fun t ω => itoSourceClip_abs_le _ _) T (q n) i }
  refine ⟨a,L,hL.coeFn_toLp,?_⟩
  apply tendsto_iff_edist_tendsto_0.mpr
  have he (n : ℕ) : edist (a n).timeLp L = eLpNorm (fun p : ℝ × Ω =>
      itoSourceDyadicElementary (itoSourceClippedProcess H (n : ℝ≥0)) T (q n) p.1 p.2-
        H (Real.toNNReal p.1) p.2) 2 (itoSourceTimeProbability P T) := by
    change edist ((a n).integrand_memLp.toLp (a n).integrand)
      (hL.toLp (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2)) = _
    rw [Lp.edist_toLp_toLp]
    congr 1
  simpa only [he] using hq

/-- A genuine original-probability-space random variable is obtained as the
L2 limit of actual elementary stochastic sums for every finite-energy source
integrand. Continuous-process and local-domain extensions are separate. -/
theorem itoSource_finite_energy_L2_integral_exists
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0)
    (hE : itoSourceExpectedEnergy P H T < ∞) :
    ∃ a : ℕ → ItoSourceDyadicElement P F T,
      ∃ L : Lp ℝ 2 (itoSourceTimeProbability P T), ∃ I : Lp ℝ 2 P,
        (L : ℝ × Ω → ℝ) =ᵐ[itoSourceTimeProbability P T]
          (fun p => H (Real.toNNReal p.1) p.2) ∧
        Tendsto (fun n => (a n).timeLp) atTop (𝓝 L) ∧
        Tendsto (fun n => (a n).integralLp hB j) atTop (𝓝 I) := by
  obtain ⟨a,L,hL,hlim⟩ := itoSource_finite_energy_dyadic_Lp_approximation P F H hH hc T hE
  obtain ⟨I,hI⟩ := itoSourceDyadicIntegral_exists_limit hB j a L hlim
  exact ⟨a,L,I,hL,hlim,hI⟩

end
end ProSto.Brownian
