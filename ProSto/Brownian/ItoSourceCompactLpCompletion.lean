import ProSto.Brownian.ItoSourceCompactDifferenceBound

/-! Actual compact continuous-path L2 completion from continuous Doob and
the derived finite-energy elementary approximation. Full original-space
martingale and cross-horizon identifications are subsequent obligations. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem itoSourceDyadicCompact_cauchy
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d) {T : ℝ≥0}
    (a : ℕ → ItoSourceDyadicElement P F T)
    (h : CauchySeq (fun n => (a n).integralLp hB j)) :
    CauchySeq (fun n => (a n).compactLp hB j) := by
  rw [Metric.cauchySeq_iff] at h ⊢
  intro ε hε
  obtain ⟨N,hN⟩ := h (ε/2) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  have hmn := hN m hm n hn
  rw [dist_eq_norm] at hmn ⊢
  exact ((a m).compactLp_difference_bound hB j (a n)).trans_lt (by linarith)

/-- Finite-energy source data yield actual compact continuous-path L2
limits of the same elementary stochastic integrals used in the scalar
completion. No uniform or compact-path convergence premise is supplied. -/
theorem itoSource_finite_energy_compact_L2_exists
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0)
    (hE : itoSourceExpectedEnergy P H T < ∞) :
    ∃ a : ℕ → ItoSourceDyadicElement P F T,
      ∃ L : Lp ℝ 2 (itoSourceTimeProbability P T), ∃ X : Lp C(Icc (0 : ℝ≥0) T,ℝ) 2 P,
        (L : ℝ × Ω → ℝ) =ᵐ[itoSourceTimeProbability P T]
          (fun p => H (Real.toNNReal p.1) p.2) ∧
        Tendsto (fun n => (a n).timeLp) atTop (𝓝 L) ∧
        Tendsto (fun n => (a n).integralLp hB j) atTop
          (𝓝 (sourceItoIntegralLp hB j H hH hc T hE)) ∧
        Tendsto (fun n => (a n).compactLp hB j) atTop (𝓝 X) := by
  obtain ⟨a,L,hL,ha,hI⟩ := sourceItoIntegralLp_approximation hB j H hH hc T hE
  obtain ⟨X,hX⟩ := cauchySeq_tendsto_of_complete (itoSourceDyadicCompact_cauchy hB j a hI.cauchySeq)
  exact ⟨a,L,X,hL,ha,hI,hX⟩

end
end ProSto.Brownian
