import ProSto.Brownian.ItoSourceEnergyCutoffBound
import ProSto.Brownian.ItoSourceGlobalFiniteEnergyProcess

/-! Actual energy-localized continuous martingales for arbitrary adapted
AE-càdlàg source inputs, without input moment assumptions. The expected
energy of each finite cutoff is proved from actual paths; no stopping,
locality or untruncated-integral convergence contract is supplied. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem sourceIto_energy_cutoff_continuous_martingale_exists
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (c : ℝ≥0∞) (hcfin : c < ∞) :
    ∃ M : ℝ≥0 → Ω → ℝ,
      StronglyAdapted F M ∧ Martingale M F P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => M t ω)) ∧ (∀ t, MemLp (M t) 2 P) ∧
      (∀ ω, M 0 ω=0) ∧ (∀ t, (∫ ω, M t ω ∂P)=0) ∧
      (∀ t, (∫⁻ ω, ENNReal.ofReal ((M t ω)^2) ∂P) ≤ c) ∧
      (∀ t, M t =ᵐ[P] (sourceItoIntegralLp hB j (sourceItoEnergyCutoff H c)
        (sourceItoEnergyCutoff_adapted F H hH c) (sourceItoEnergyCutoff_cadlag_ae P H hc c) t
        (sourceItoEnergyCutoff_locallyFiniteExpectedEnergy P F H hH hc hcfin t) : Ω → ℝ)) := by
  let K := sourceItoEnergyCutoff H c
  let hK := sourceItoEnergyCutoff_adapted F H hH c
  let hKc := sourceItoEnergyCutoff_cadlag_ae P H hc c
  let hKE := sourceItoEnergyCutoff_locallyFiniteExpectedEnergy P F H hH hc hcfin
  obtain ⟨M,hA,hM,hC,h2,h0,hmean,hI,hvar⟩ :=
    sourceIto_global_finite_energy_continuous_martingale_exists hB j K hK hKc hKE
  refine ⟨M,hA,hM,hC,h2,h0,hmean,?_,hI⟩
  intro t
  have hKm (s : ℝ≥0) : Measurable (K s) := (hK s).mono (F.le s) le_rfl
  have hi := (itoSourceExpectedEnergy_iff_memLp P K hKm hKc t).mp (hKE t)
  have he : itoSourceExpectedEnergy P K t=ENNReal.ofReal
      (∫ p : ℝ × Ω, (K (Real.toNNReal p.1) p.2)^2 ∂itoSourceTimeProbability P t) := by
    rw [itoSourceExpectedEnergy_eq_product P K hKm hKc t]
    exact (ofReal_integral_eq_lintegral_ofReal hi.integrable_sq
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).symm
  calc
    _ = ENNReal.ofReal (∫ ω, (M t ω)^2 ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (h2 t).integrable_sq
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).symm
    _ = ENNReal.ofReal (∫ p : ℝ × Ω, (K (Real.toNNReal p.1) p.2)^2 ∂itoSourceTimeProbability P t) :=
      congrArg ENNReal.ofReal (hvar t)
    _ = itoSourceExpectedEnergy P K t := he.symm
    _ ≤ c := sourceItoEnergyCutoff_expectedEnergy_le P F H hH hc c t

end
end ProSto.Brownian
