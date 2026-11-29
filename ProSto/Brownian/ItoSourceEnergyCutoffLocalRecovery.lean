import ProSto.Brownian.ItoSourceEnergyLocalizedMartingales

/-! Energy cutoffs recover every source path locally, eventually in the
cutoff index. This is actual input recovery, not an assumed integral
locality, stopping or stochastic-output convergence contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem sourceItoEnergyCutoff_locally_eventually_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ t : ℝ≥0, t ≤ T → sourceItoEnergyCutoff H (n : ℝ≥0∞) t ω=H t ω := by
  filter_upwards [sourceItoLocalEnergy_source_ae P H hc] with ω hω T
  obtain ⟨N,hN⟩ := ENNReal.exists_nat_gt (hω T).2.ne
  refine ⟨N,?_⟩
  intro n hn t ht
  have hbound : sourceItoLocalEnergy H t ω < (n : ℝ≥0∞) :=
    ((sourceItoLocalEnergy_monotone H ω ht).trans_lt hN).trans_le (by exact_mod_cast hn)
  exact ite_eq_left hbound

theorem sourceItoEnergyCutoff_local_error_energy_eventually_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (H : ℝ≥0 → Ω → ℝ) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∀ᶠ n : ℕ in atTop,
      itoSourcePathwiseEnergy (fun t ω => sourceItoEnergyCutoff H (n : ℝ≥0∞) t ω-H t ω) T ω=0 := by
  filter_upwards [sourceItoEnergyCutoff_locally_eventually_eq P H hc] with ω hω T
  obtain ⟨N,hN⟩ := hω T
  apply eventually_atTop.mpr
  refine ⟨N,?_⟩
  intro n hn
  unfold itoSourcePathwiseEnergy
  have he : (fun r : ℝ => ENNReal.ofReal
      ((sourceItoEnergyCutoff H (n : ℝ≥0∞) (Real.toNNReal r) ω-H (Real.toNNReal r) ω)^2))
      =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))] fun _ => (0 : ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [hN n hn _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
    simp
  rw [lintegral_congr_ae he,lintegral_zero]

end
end ProSto.Brownian
