import ProSto.Martingales.ContinuousLocalDyadicBadCoefficients
import ProSto.Martingales.ContinuousLocalQuadraticUniformIntegrability

/-! Small expected quadratic energy on the actual bad-coefficient events.
Uniformity over all finer grids follows from derived uniform integrability
and AE path continuity, without a desired rare-event-energy contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

theorem continuousLocal_dyadic_bad_quadratic_energy_small {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℕ)
    (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (∫ ω in continuousLocal_dyadicBadCoefficients M T ε n,
        continuousLocal_gridQuadraticSum M (continuousLocal_physicalDyadicTime (n+m))
          (T*(2 : ℕ)^(n+m)) ω ∂P) ≤ η := by
  let Q (q : ℕ) := continuousLocal_gridQuadraticSum M (continuousLocal_physicalDyadicTime q) (T*(2 : ℕ)^q)
  have hui : UnifIntegrable Q 1 P := continuousLocal_gridQuadraticFamily_unifIntegrable hM K hK hbM
    continuousLocal_physicalDyadicTime continuousLocal_physicalDyadicTime_mono (fun q => T*(2 : ℕ)^q)
  obtain ⟨δ,hδ,hδbound⟩ := unifIntegrable_iff'.1 hui (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  have hm : ∀ t, Measurable (M t) := fun t => ((hM.stronglyMeasurable t).mono (F.le t)).measurable
  have hp := continuousLocal_dyadicBadCoefficients_probability P M hm hc T ε hε
  filter_upwards [hp.eventually (eventually_lt_nhds hδ)] with n hn
  intro m
  have hnorm := hδbound (n+m) (continuousLocal_dyadicBadCoefficients M T ε n)
    (continuousLocal_dyadicBadCoefficients_measurable M hm T ε n) hn.le
  have hi : Integrable (Q (n+m)) P := continuousLocal_gridQuadraticSum_integrable hM K hbM _
    (continuousLocal_physicalDyadicTime_mono (n+m)) _
  have hpos : ∀ᵐ ω ∂P, 0 ≤ Q (n+m) ω := Eventually.of_forall (fun ω =>
    Finset.sum_nonneg (fun i hi => sq_nonneg _))
  rw [← continuousLocal_nonnegative_restricted_norm P (Q (n+m)) hi hpos] at hnorm
  exact (ENNReal.ofReal_le_ofReal_iff hη.le).1 hnorm

end
end ProSto.Martingales
