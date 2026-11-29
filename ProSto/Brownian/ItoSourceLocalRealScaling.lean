import ProSto.Brownian.ItoSourceLocalAdditivity

/-! Arbitrary real scaling of the actual local integral, without input
moments. Negative and zero scalars use the same derived localization. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma sourceItoLocalIntegral_smul_horizon
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d) (r : ℝ)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))
    (R : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ R →
      sourceItoLocalIntegral hB j (sourceItoScaledProcess r H) (sourceItoScaledProcess_adapted r H hH)
        (sourceItoScaledProcess_cadlag r H hc) t ω=r*sourceItoLocalIntegral hB j H hH hc t ω := by
  let U := sourceItoEnergyCutoffSequence H
  let hUA (n : ℕ) := sourceItoEnergyCutoffSequence_adapted F H hH n
  let hUC (n : ℕ) := sourceItoEnergyCutoffSequence_cadlag P H hc n
  let hUE (n : ℕ) := sourceItoEnergyCutoffSequence_finiteEnergy P F H hH hc n
  let hSA := sourceItoScaledProcess_adapted r H hH
  let hSC := sourceItoScaledProcess_cadlag r H hc
  let Cn (n : ℕ) : Set Ω := {ω | sourceItoLocalEnergy H R ω < ((n+1 : ℕ) : ℝ≥0∞)}
  have hHU (n : ℕ) : ∀ ω ∈ Cn n, ∀ t : ℝ≥0, t ≤ R → H t ω=U n t ω := by
    intro ω hmem t ht
    have he := (sourceItoLocalEnergy_monotone H ω ht).trans_lt hmem
    change H t ω=(if sourceItoLocalEnergy H t ω < ((n+1 : ℕ) : ℝ≥0∞) then H t ω else 0)
    rw [ite_eq_left he]
  have hComp (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ Cn n → ∀ t : ℝ≥0, t ≤ R →
      sourceItoLocalIntegral hB j (sourceItoScaledProcess r H) hSA hSC t ω=
      r*sourceItoLocalIntegral hB j H hH hc t ω := by
    have hScaled := sourceItoLocalIntegral_event_locality_of_eq_before hB j (sourceItoScaledProcess r H)
      (sourceItoScaledProcess r (U n)) hSA (sourceItoScaledProcess_adapted r _ (hUA n))
      hSC (sourceItoScaledProcess_cadlag r _ (hUC n)) (Cn n) R (by
        intro ω hmem t ht
        change r*H t ω=r*U n t ω
        rw [hHU n ω hmem t ht])
    have hIH := sourceItoLocalIntegral_event_locality_of_eq_before hB j H (U n) hH (hUA n)
      hc (hUC n) (Cn n) R (hHU n)
    have hLin := sourceItoLocalIntegral_smul_finite_energy hB j r (U n) (hUA n) (hUC n) (hUE n)
    filter_upwards [hScaled,hIH,hLin] with ω hs hh hlin hmem t ht
    exact (hs hmem t ht).trans ((hlin t).trans (congrArg (r*·) (hh hmem t ht).symm))
  have hall := ae_all_iff.mpr hComp
  filter_upwards [hall,sourceItoLocalEnergy_source_ae P H hc] with ω hω hfin t ht
  obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (hfin R).2.ne
  have hn' : sourceItoLocalEnergy H R ω < ((n+1 : ℕ) : ℝ≥0∞) :=
    hn.trans_le (by exact_mod_cast Nat.le_succ n)
  exact hω n hn' t ht

theorem sourceItoLocalIntegral_smul
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d) (r : ℝ)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      sourceItoLocalIntegral hB j (sourceItoScaledProcess r H) (sourceItoScaledProcess_adapted r H hH)
        (sourceItoScaledProcess_cadlag r H hc) t ω=r*sourceItoLocalIntegral hB j H hH hc t ω := by
  have he := ae_all_iff.mpr (fun n : ℕ => sourceItoLocalIntegral_smul_horizon hB j r H hH hc ((n : ℝ≥0)+1))
  filter_upwards [he] with ω hω t
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact hω n t (hn.trans (le_add_of_nonneg_right bot_le))

end
end ProSto.Brownian
