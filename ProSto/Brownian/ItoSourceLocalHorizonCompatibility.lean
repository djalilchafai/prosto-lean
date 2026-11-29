import ProSto.Brownian.ItoSourceLocalIntegral

/-! Local construction agrees with the finite-horizon L2 completion when
energy is finite only on that horizon. No expected-energy condition after
the observation horizon is required. Endpoint values of time cutoffs are
handled through actual Lebesgue-null singleton sets. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}

lemma sourceItoRealEnergy_zero_of_zero_strict_before
    (H : ℝ≥0 → Ω → ℝ) (ω : Ω) (T : ℝ≥0)
    (hH : ∀ t : ℝ≥0, t < T → H t ω=0) : sourceItoRealEnergy H T ω=0 := by
  unfold sourceItoRealEnergy sourceItoLocalEnergy
  have he : (fun r : ℝ => ENNReal.ofReal ((sourceItoProgressiveRepresentative H (Real.toNNReal r) ω)^2))
      =ᵐ[(volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))] fun _ => (0 : ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (T : ℝ))] with r hr hne
    have hrt : Real.toNNReal r < T := by
      have he : ((Real.toNNReal r : ℝ≥0) : ℝ)=r := Real.coe_toNNReal _ hr.1.le
      exact_mod_cast (show ((Real.toNNReal r : ℝ≥0) : ℝ) < (T : ℝ) by rw [he]; exact lt_of_le_of_ne hr.2 hne)
    rw [sourceItoProgressiveRepresentative_zero_of_zero_before H ω (Real.toNNReal r)
      (fun t ht => hH t (ht.trans_lt hrt)) le_rfl]
    simp
  rw [lintegral_congr_ae he,lintegral_zero,ENNReal.toReal_zero]

lemma sourceItoCutoff_locallyFiniteExpectedEnergy
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0)
    (hE : itoSourceExpectedEnergy P H T < ∞) :
    ItoSourceLocallyFiniteExpectedEnergy P (sourceItoCutoff H T) := by
  intro U
  by_cases hTU : T ≤ U
  · exact sourceItoCutoff_expectedEnergy_finite H hH hc hTU hE
  · exact itoSourceExpectedEnergy_finite_mono _
      (fun t => (sourceItoCutoff_adapted H hH T t).mono (F.le t) le_rfl)
      (sourceItoCutoff_cadlag H hc T) (le_of_not_ge hTU)
      (sourceItoCutoff_expectedEnergy_finite H hH hc le_rfl hE)

lemma sourceItoLocalIntegral_horizon_class
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (T : ℝ≥0)
    (hE : itoSourceExpectedEnergy P H T < ∞) :
    sourceItoLocalIntegral hB j H hH hc T =ᵐ[P]
      (sourceItoIntegralLp hB j H hH hc T hE : Ω → ℝ) := by
  let J := sourceItoLocalCutoffFamily hB j H hH hc
  let K := sourceItoCutoff H T
  let hKA := sourceItoCutoff_adapted H hH T
  let hKC := sourceItoCutoff_cadlag H hc T
  let hKE := sourceItoCutoff_locallyFiniteExpectedEnergy H hH hc T hE
  obtain ⟨M,hMA,hMM,hMC,hM2,hM0,hMmean,hMI,hMvar⟩ :=
    sourceIto_global_finite_energy_continuous_martingale_exists hB j K hKA hKC hKE
  have hloc (n : ℕ) : ∀ᵐ ω ∂P,
      sourceItoLocalEnergy H T ω < ((n+1 : ℕ) : ℝ≥0∞) →
      ∀ t : ℝ≥0, t ≤ T → J.process n t ω=M t ω := by
    let L := sourceItoEnergyCutoffSequence H n
    let hLA := sourceItoEnergyCutoffSequence_adapted F H hH n
    let hLC := sourceItoEnergyCutoffSequence_cadlag P H hc n
    let hLE := sourceItoEnergyCutoffSequence_finiteEnergy P F H hH hc n
    let D := sourceItoDifference L K
    let hDA := sourceItoDifference_adapted L K hLA hKA
    let hDC := sourceItoDifference_cadlag L K hLC hKC
    have hQ := sourceIto_completed_process_difference_quadratic hB j L K hLA hKA hLC hKC
      hLE hKE (J.process n) M (J.adapted n) hMA (J.integral n) hMI
    have hDiffC : ∀ᵐ ω ∂P, Continuous (fun t => J.process n t ω-M t ω) := by
      filter_upwards [J.continuous_ae n,hMC] with ω hj hm
      exact hj.sub hm
    have hA : StronglyAdapted F (sourceItoRealEnergy D) :=
      fun t => (sourceItoRealEnergy_adapted F D hDA t).stronglyMeasurable
    have hzero (ω : Ω) : J.process n 0 ω-M 0 ω=0 := by rw [J.zero,hM0,sub_self]
    have hh := itoSource_quadratic_zero_energy_locality P F
      (fun t ω => J.process n t ω-M t ω) (sourceItoRealEnergy D)
      hQ.1 hA hQ.2 hDiffC (sourceItoRealEnergy_continuous_ae P D hDC)
      (sourceItoRealEnergy_monotone_ae P D hDC) hzero (sourceItoRealEnergy_zero D)
      {ω | sourceItoLocalEnergy H T ω < ((n+1 : ℕ) : ℝ≥0∞)} T (by
        intro ω hω
        apply sourceItoRealEnergy_zero_of_zero_strict_before
        intro t ht
        have he := (sourceItoLocalEnergy_monotone H ω ht.le).trans_lt hω
        change (if sourceItoLocalEnergy H t ω < ((n+1 : ℕ) : ℝ≥0∞) then H t ω else 0)-
          (if t < T then H t ω else 0)=0
        rw [ite_eq_left he,ite_eq_left ht,sub_self])
    filter_upwards [hh] with ω hω he t ht
    exact sub_eq_zero.mp (hω he t ht)
  have hall := ae_all_iff.mpr hloc
  have hGM : sourceItoLocalIntegral hB j H hH hc T =ᵐ[P] M T := by
    filter_upwards [hall,J.localProcess_agrees T,sourceItoLocalEnergy_source_ae P H hc]
      with ω hω hG hfin
    obtain ⟨n,hn⟩ := ENNReal.exists_nat_gt (hfin T).2.ne
    have hn' : sourceItoLocalEnergy H T ω < ((n+1 : ℕ) : ℝ≥0∞) :=
      hn.trans_le (by exact_mod_cast Nat.le_succ n)
    exact (hG n hn' T le_rfl).trans (hω n hn' T le_rfl)
  have hIdent := hMI T
  rw [sourceItoIntegralLp_cutoff hB j H hH hc le_rfl hE] at hIdent
  exact hGM.trans hIdent

end
end ProSto.Brownian
