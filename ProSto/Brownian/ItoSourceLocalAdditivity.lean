import ProSto.Brownian.ItoSourceLocalFiniteEnergyLinearity

/-! Real additivity of the actual local integral on the full adapted
AE-càdlàg domain. No finite expected-energy premise is imposed on either
input or on their sum. Actual stochastic locality is derived upstream. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma sourceItoLocalIntegral_add_horizon
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H K : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hK : Adapted F K)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω))
    (R : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ R →
      sourceItoLocalIntegral hB j (sourceItoSum H K) (sourceItoSum_adapted H K hH hK)
        (sourceItoSum_cadlag H K hc hkc) t ω=
      sourceItoLocalIntegral hB j H hH hc t ω+sourceItoLocalIntegral hB j K hK hkc t ω := by
  let U := sourceItoEnergyCutoffSequence H
  let V := sourceItoEnergyCutoffSequence K
  let hUA (m : ℕ) := sourceItoEnergyCutoffSequence_adapted F H hH m
  let hVA (n : ℕ) := sourceItoEnergyCutoffSequence_adapted F K hK n
  let hUC (m : ℕ) := sourceItoEnergyCutoffSequence_cadlag P H hc m
  let hVC (n : ℕ) := sourceItoEnergyCutoffSequence_cadlag P K hkc n
  let hUE (m : ℕ) := sourceItoEnergyCutoffSequence_finiteEnergy P F H hH hc m
  let hVE (n : ℕ) := sourceItoEnergyCutoffSequence_finiteEnergy P F K hK hkc n
  let hSA := sourceItoSum_adapted H K hH hK
  let hSC := sourceItoSum_cadlag H K hc hkc
  let Cmn (m n : ℕ) : Set Ω := {ω | sourceItoLocalEnergy H R ω < ((m+1 : ℕ) : ℝ≥0∞) ∧
    sourceItoLocalEnergy K R ω < ((n+1 : ℕ) : ℝ≥0∞)}
  have hHU (m n : ℕ) : ∀ ω ∈ Cmn m n, ∀ t : ℝ≥0, t ≤ R → H t ω=U m t ω := by
    intro ω hmem t ht
    have he := (sourceItoLocalEnergy_monotone H ω ht).trans_lt hmem.1
    change H t ω=(if sourceItoLocalEnergy H t ω < ((m+1 : ℕ) : ℝ≥0∞) then H t ω else 0)
    rw [ite_eq_left he]
  have hKV (m n : ℕ) : ∀ ω ∈ Cmn m n, ∀ t : ℝ≥0, t ≤ R → K t ω=V n t ω := by
    intro ω hmem t ht
    have he := (sourceItoLocalEnergy_monotone K ω ht).trans_lt hmem.2
    change K t ω=(if sourceItoLocalEnergy K t ω < ((n+1 : ℕ) : ℝ≥0∞) then K t ω else 0)
    rw [ite_eq_left he]
  have hComp (m n : ℕ) : ∀ᵐ ω ∂P, ω ∈ Cmn m n → ∀ t : ℝ≥0, t ≤ R →
      sourceItoLocalIntegral hB j (sourceItoSum H K) hSA hSC t ω=
      sourceItoLocalIntegral hB j H hH hc t ω+sourceItoLocalIntegral hB j K hK hkc t ω := by
    have hSum := sourceItoLocalIntegral_event_locality_of_eq_before hB j (sourceItoSum H K)
      (sourceItoSum (U m) (V n)) hSA (sourceItoSum_adapted _ _ (hUA m) (hVA n))
      hSC (sourceItoSum_cadlag _ _ (hUC m) (hVC n)) (Cmn m n) R (by
        intro ω hmem t ht
        simp only [sourceItoSum_apply,hHU m n ω hmem t ht,hKV m n ω hmem t ht])
    have hIH := sourceItoLocalIntegral_event_locality_of_eq_before hB j H (U m) hH (hUA m)
      hc (hUC m) (Cmn m n) R (hHU m n)
    have hIK := sourceItoLocalIntegral_event_locality_of_eq_before hB j K (V n) hK (hVA n)
      hkc (hVC n) (Cmn m n) R (hKV m n)
    have hLin := sourceItoLocalIntegral_add_finite_energy hB j (U m) (V n) (hUA m) (hVA n)
      (hUC m) (hVC n) (hUE m) (hVE n)
    filter_upwards [hSum,hIH,hIK,hLin] with ω hs hh hk hlin hmem t ht
    exact (hs hmem t ht).trans ((hlin t).trans (congrArg₂ (·+·) (hh hmem t ht).symm (hk hmem t ht).symm))
  have hall := ae_all_iff.mpr (fun m => ae_all_iff.mpr (fun n => hComp m n))
  filter_upwards [hall,sourceItoLocalEnergy_source_ae P H hc,sourceItoLocalEnergy_source_ae P K hkc]
    with ω hω hfinH hfinK t ht
  obtain ⟨m,hm⟩ := ENNReal.exists_nat_gt (hfinH R).2.ne
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (hfinK R).2.ne
  have hm' : sourceItoLocalEnergy H R ω < ((m+1 : ℕ) : ℝ≥0∞) :=
    hm.trans_le (by exact_mod_cast Nat.le_succ m)
  have hn' : sourceItoLocalEnergy K R ω < ((n+1 : ℕ) : ℝ≥0∞) :=
    hn.trans_le (by exact_mod_cast Nat.le_succ n)
  exact hω m n ⟨hm',hn'⟩ t ht

theorem sourceItoLocalIntegral_add
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H K : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hK : Adapted F K)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (hkc : ∀ᵐ ω ∂P, IsCadlag (fun t => K t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      sourceItoLocalIntegral hB j (sourceItoSum H K) (sourceItoSum_adapted H K hH hK)
        (sourceItoSum_cadlag H K hc hkc) t ω=
      sourceItoLocalIntegral hB j H hH hc t ω+sourceItoLocalIntegral hB j K hK hkc t ω := by
  have he := ae_all_iff.mpr (fun n : ℕ => sourceItoLocalIntegral_add_horizon hB j H K hH hK hc hkc ((n : ℝ≥0)+1))
  filter_upwards [he] with ω hω t
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact hω n t (hn.trans (le_add_of_nonneg_right bot_le))

end
end ProSto.Brownian
