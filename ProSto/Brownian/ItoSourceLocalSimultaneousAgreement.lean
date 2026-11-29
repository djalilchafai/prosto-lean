import ProSto.Brownian.ItoSourceLocalConstruction

/-! Continuous versions upgrade fixed-time local agreements to one full
event valid at all times and all cutoff indices, including random times. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

lemma itoSource_continuous_open_domain_ae_equality
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℝ≥0 → Ω → ℝ≥0∞) (M N : ℝ≥0 → Ω → ℝ) (c : ℝ≥0∞)
    (hA : ∀ᵐ ω ∂P, Continuous (fun t => A t ω))
    (hM : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hN : ∀ᵐ ω ∂P, Continuous (fun t => N t ω))
    (heq : ∀ t, ∀ᵐ ω ∂P, A t ω < c → M t ω=N t ω) :
    ∀ᵐ ω ∂P, ∀ t, A t ω < c → M t ω=N t ω := by
  obtain ⟨D,hD,hDense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hq : ∀ᵐ ω ∂P, ∀ t ∈ D, A t ω < c → M t ω=N t ω :=
    (ae_ball_iff hD).mpr (fun t _ => heq t)
  filter_upwards [hA,hM,hN,hq] with ω ha hm hn hω t ht
  by_contra hbad
  have hopen : IsOpen {s : ℝ≥0 | A s ω < c ∧ M s ω ≠ N s ω} :=
    (isOpen_lt ha continuous_const).inter (isClosed_eq hm hn).isOpen_compl
  obtain ⟨s,hs,hsbad⟩ := hDense.exists_mem_open hopen ⟨t,ht,hbad⟩
  exact hsbad.2 (hω s hs hsbad.1)

lemma SourceItoCutoffFamily.localProcess_agrees_simultaneously
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    {hB : IsSourceFilteredBrownianFromStart d P F B} {j : Fin d}
    {H : ℝ≥0 → Ω → ℝ} {hH : Adapted F H}
    {hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)}
    (J : SourceItoCutoffFamily hB j H hH hc) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ t : ℝ≥0,
      sourceItoLocalEnergy H t ω < ((n+1 : ℕ) : ℝ≥0∞) →
      J.localProcess t ω=J.process n t ω := by
  apply ae_all_iff.mpr
  intro n
  apply itoSource_continuous_open_domain_ae_equality P (sourceItoLocalEnergy H)
    J.localProcess (J.process n) ((n+1 : ℕ) : ℝ≥0∞)
    (sourceItoLocalEnergy_continuous_ae P H hc) J.localProcess_continuous_ae (J.continuous_ae n)
  intro t
  exact (J.localProcess_agrees t).mono (fun ω hω he => hω n he t le_rfl)

end
end ProSto.Brownian
