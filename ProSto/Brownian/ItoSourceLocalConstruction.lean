import ProSto.Brownian.ItoSourceLocalFiniteEnergyCompatibility

/-! Actual original-space local Itô construction for arbitrary adapted
AE-càdlàg real integrands. Global expected energy is not a premise.
The localizing stopping-time/martingale formulation is a subsequent
obligation; no general SDE theorem is asserted here. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem sourceIto_local_cadlag_continuous_integral_exists
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    ∃ J : SourceItoCutoffFamily hB j H hH hc, ∃ G : ℝ≥0 → Ω → ℝ,
      StronglyAdapted F G ∧ (∀ᵐ ω ∂P, Continuous (fun t => G t ω)) ∧
      (∀ ω, G 0 ω=0) ∧
      (∀ R : ℝ≥0, ∀ᵐ ω ∂P, ∀ n : ℕ,
        sourceItoLocalEnergy H R ω < ((n+1 : ℕ) : ℝ≥0∞) →
        ∀ t : ℝ≥0, t ≤ R → G t ω=J.process n t ω) ∧
      (∀ (R : ℝ≥0) (ε : ℝ), 0 < ε →
        Tendsto (fun n : ℕ => P {ω | ε ≤ pathSupremum
          (B := fun t ω => |J.process n t ω-G t ω|) R ω}) atTop (𝓝 0)) ∧
      (∀ (hE : ItoSourceLocallyFiniteExpectedEnergy P H) (t : ℝ≥0),
        G t =ᵐ[P] (sourceItoIntegralLp hB j H hH hc t (hE t) : Ω → ℝ)) := by
  obtain ⟨J⟩ := sourceItoCutoffFamily_exists hB j H hH hc
  exact ⟨J,J.localProcess,J.localProcess_adapted,J.localProcess_continuous_ae,
    J.localProcess_zero,J.localProcess_agrees,fun R ε hε => J.localProcess_ucp R hε,
    J.localProcess_integral⟩

end
end ProSto.Brownian
