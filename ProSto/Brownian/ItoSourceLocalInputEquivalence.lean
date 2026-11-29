import ProSto.Brownian.ItoSourceFiniteEnergyEventLocality

/-! Actual local time×probability input equivalence, including inputs of
infinite expected energy. Event-local input equality is propagated through
the constructed canonical cutoff integrals; output locality is derived. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem sourceItoLocalIntegral_event_locality
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H K : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hK : Adapted F K)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω)) (C : Set Ω) (R : ℝ≥0)
    (hInput : ∀ᵐ ω ∂P, ω ∈ C →
      (fun r : ℝ => H (Real.toNNReal r) ω) =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 (R : ℝ))]
        (fun r => K (Real.toNNReal r) ω)) :
    ∀ᵐ ω ∂P, ω ∈ C → ∀ t : ℝ≥0, t ≤ R →
      sourceItoLocalIntegral hB j H hH hc t ω=sourceItoLocalIntegral hB j K hK hkc t ω := by
  let J := sourceItoLocalCutoffFamily hB j H hH hc
  let L := sourceItoLocalCutoffFamily hB j K hK hkc
  let U := sourceItoEnergyCutoffSequence H
  let V := sourceItoEnergyCutoffSequence K
  let hUA (m : ℕ) := sourceItoEnergyCutoffSequence_adapted F H hH m
  let hVA (n : ℕ) := sourceItoEnergyCutoffSequence_adapted F K hK n
  let hUC (m : ℕ) := sourceItoEnergyCutoffSequence_cadlag P H hc m
  let hVC (n : ℕ) := sourceItoEnergyCutoffSequence_cadlag P K hkc n
  let hUE (m : ℕ) := sourceItoEnergyCutoffSequence_finiteEnergy P F H hH hc m
  let hVE (n : ℕ) := sourceItoEnergyCutoffSequence_finiteEnergy P F K hK hkc n
  let Cmn (m n : ℕ) : Set Ω := {ω | ω ∈ C ∧
    sourceItoLocalEnergy H R ω < ((m+1 : ℕ) : ℝ≥0∞) ∧ sourceItoLocalEnergy K R ω < ((n+1 : ℕ) : ℝ≥0∞)}
  have hCutInput (m n : ℕ) : ∀ᵐ ω ∂P, ω ∈ Cmn m n →
      (fun r : ℝ => U m (Real.toNNReal r) ω) =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 (R : ℝ))]
        (fun r => V n (Real.toNNReal r) ω) := by
    filter_upwards [hInput] with ω hω hmem
    filter_upwards [hω hmem.1,ae_restrict_mem measurableSet_Ioc] with r hr htime
    have hs : Real.toNNReal r ≤ R := Real.toNNReal_le_iff_le_coe.mpr htime.2
    have heH := (sourceItoLocalEnergy_monotone H ω hs).trans_lt hmem.2.1
    have heK := (sourceItoLocalEnergy_monotone K ω hs).trans_lt hmem.2.2
    change (if sourceItoLocalEnergy H (Real.toNNReal r) ω < ((m+1 : ℕ) : ℝ≥0∞) then H (Real.toNNReal r) ω else 0)=
      (if sourceItoLocalEnergy K (Real.toNNReal r) ω < ((n+1 : ℕ) : ℝ≥0∞) then K (Real.toNNReal r) ω else 0)
    rw [ite_eq_left heH,ite_eq_left heK]
    exact hr
  have hLoc (m n : ℕ) : ∀ᵐ ω ∂P, ω ∈ Cmn m n → ∀ t : ℝ≥0, t ≤ R → J.process m t ω=L.process n t ω :=
    itoSource_finite_energy_event_locality hB j (U m) (V n) (hUA m) (hVA n) (hUC m) (hVC n)
      (hUE m) (hVE n) (J.process m) (L.process n) (J.adapted m) (L.adapted n)
      (J.continuous_ae m) (L.continuous_ae n) (J.zero m) (L.zero n) (J.integral m) (L.integral n)
      (Cmn m n) R (hCutInput m n)
  have hall := ae_all_iff.mpr (fun m => ae_all_iff.mpr (fun n => hLoc m n))
  filter_upwards [hall,J.localProcess_agrees R,L.localProcess_agrees R,
    sourceItoLocalEnergy_source_ae P H hc,sourceItoLocalEnergy_source_ae P K hkc]
    with ω hω hJ hL hfinH hfinK hmem t ht
  obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt (hfinH R).2.ne
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (hfinK R).2.ne
  have hm' : sourceItoLocalEnergy H R ω < ((m+1 : ℕ) : ℝ≥0∞) :=
    hm.trans_le (by exact_mod_cast Nat.le_succ m)
  have hn' : sourceItoLocalEnergy K R ω < ((n+1 : ℕ) : ℝ≥0∞) :=
    hn.trans_le (by exact_mod_cast Nat.le_succ n)
  exact (hJ m hm' t ht).trans ((hω m n ⟨hmem,hm',hn'⟩ t ht).trans (hL n hn' t ht).symm)

lemma sourceItoLocalIntegral_event_locality_of_eq_before
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H K : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hK : Adapted F K)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω)) (C : Set Ω) (R : ℝ≥0)
    (hInput : ∀ ω ∈ C, ∀ t : ℝ≥0, t ≤ R → H t ω=K t ω) :
    ∀ᵐ ω ∂P, ω ∈ C → ∀ t : ℝ≥0, t ≤ R →
      sourceItoLocalIntegral hB j H hH hc t ω=sourceItoLocalIntegral hB j K hK hkc t ω := by
  apply sourceItoLocalIntegral_event_locality hB j H K hH hK hc hkc C R
  filter_upwards with ω hmem
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hInput ω hmem (Real.toNNReal r) (Real.toNNReal_le_iff_le_coe.mpr hr.2)

theorem sourceItoLocalIntegral_ae_congr_horizon
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H K : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hK : Adapted F K)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω)) (R : ℝ≥0)
    (hInput : (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2) =ᵐ[itoSourceTimeProbability P R]
      (fun p => K (Real.toNNReal p.1) p.2)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ R →
      sourceItoLocalIntegral hB j H hH hc t ω=sourceItoLocalIntegral hB j K hK hkc t ω := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 (R : ℝ))
  have hswap := (Measure.measurePreserving_swap (μ := P) (ν := μ)).quasiMeasurePreserving.ae hInput
  have hfiber := Measure.ae_ae_of_ae_prod hswap
  have hIn : ∀ᵐ ω ∂P, ω ∈ (univ : Set Ω) →
      (fun r : ℝ => H (Real.toNNReal r) ω) =ᵐ[μ] (fun r => K (Real.toNNReal r) ω) :=
    hfiber.mono (fun ω hω _ => hω)
  exact (sourceItoLocalIntegral_event_locality hB j H K hH hK hc hkc univ R hIn).mono
    (fun ω hω => hω (mem_univ ω))

theorem sourceItoLocalIntegral_indistinguishable_of_local_ae
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H K : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hK : Adapted F K)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω))
    (hInput : ∀ R : ℝ≥0, (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2) =ᵐ[itoSourceTimeProbability P R]
      (fun p => K (Real.toNNReal p.1) p.2)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      sourceItoLocalIntegral hB j H hH hc t ω=sourceItoLocalIntegral hB j K hK hkc t ω := by
  have he : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ (n : ℝ≥0)+1 →
      sourceItoLocalIntegral hB j H hH hc t ω=sourceItoLocalIntegral hB j K hK hkc t ω :=
    fun n => sourceItoLocalIntegral_ae_congr_horizon hB j H K hH hK hc hkc _ (hInput _)
  filter_upwards [ae_all_iff.mpr he] with ω hω t
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact hω n t (hn.trans (le_add_of_nonneg_right bot_le))

end
end ProSto.Brownian
