import ProSto.Martingales.ContinuousLocalCompactOscillationProbability
import ProSto.Martingales.ContinuousLocalQuadraticUniformIntegrability

/-! Actual compact oscillation events have uniformly small quadratic energy
over every family of finite monotone grids. Uniform integrability follows
from the derived grid-independent second moments, with no target contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_compact_rare_grid_energy {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℝ≥0)
    (a : ι → ℕ → ℝ≥0) (ha : ∀ i, Monotone (a i)) (N : ι → ℕ)
    (ε η : ℝ) (hε : 0<ε) (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ι,
      (∫ ω in continuousLocal_compactOscillationEvent P M hc T ε n,
        continuousLocal_gridQuadraticSum M (a q) (N q) ω ∂P) ≤ η := by
  let Q (q : ι) := continuousLocal_gridQuadraticSum M (a q) (N q)
  have hui : UnifIntegrable Q 1 P := continuousLocal_gridQuadraticFamily_unifIntegrable hM K hK hbM a ha N
  obtain ⟨δ,hδ,hδbound⟩ := unifIntegrable_iff'.1 hui (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  have hm : ∀ t, Measurable (M t) := fun t => ((hM.stronglyMeasurable t).mono (F.le t)).measurable
  have hp := continuousLocal_compactOscillationEvent_probability_zero P M hm hc T ε hε
  filter_upwards [hp.eventually (eventually_lt_nhds hδ)] with n hn
  intro q
  have hnorm := hδbound q (continuousLocal_compactOscillationEvent P M hc T ε n)
    (continuousLocal_compactOscillationEvent_measurable P M hm hc T ε n) hn.le
  have hi : Integrable (Q q) P := continuousLocal_gridQuadraticSum_integrable hM K hbM (a q) (ha q) (N q)
  have hpos : ∀ᵐ ω ∂P, 0 ≤ Q q ω := Eventually.of_forall (fun ω =>
    Finset.sum_nonneg (fun i hi => sq_nonneg _))
  rw [← continuousLocal_nonnegative_restricted_norm P (Q q) hi hpos] at hnorm
  exact (ENNReal.ofReal_le_ofReal_iff hη.le).1 hnorm

end
end ProSto.Martingales
