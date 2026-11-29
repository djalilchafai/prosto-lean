import ProSto.Poisson.InsurancePoissonRuinLadderStoppedRestart

/-! Independence of the actual stopped future from all events known at the
stopping time, derived by its countable finite-atom partition. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Poisson

theorem insuranceRuinLadderStoppedTail_past_event {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (heq : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime (insuranceRuinLadderFiltration Z hZ) τ)
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤)
    (B : Set Ω) (hB : MeasurableSet[hτ.measurableSpace] B)
    (A : Set (ℕ → ℝ)) (hA : MeasurableSet A) :
    P (B ∩ insuranceRuinLadderStoppedTail Z τ ⁻¹' A) =
      P B * P ((fun ω i => Z i ω) ⁻¹' A) := by
  have hBm : MeasurableSet B := hτ.measurableSpace_le _ hB
  have hm := insuranceRuinLadderStoppedTail_measurable Z hZ τ hτ
  have hatom (n : ℕ) :
      P ((B ∩ insuranceRuinLadderStoppedTail Z τ ⁻¹' A) ∩ {ω | τ ω = n}) =
        P (B ∩ {ω | τ ω = n}) * P ((fun ω i => Z i ω) ⁻¹' A) := by
    have hBn : MeasurableSet[insuranceRuinLadderFiltration Z hZ n] (B ∩ {ω | τ ω = n}) :=
      (hτ.measurableSet_inter_eq_iff B n).mp (hB.inter (hτ.measurableSet_eq' n))
    have hset : (B ∩ insuranceRuinLadderStoppedTail Z τ ⁻¹' A) ∩ {ω | τ ω = n} =
        (B ∩ {ω | τ ω = n}) ∩ insuranceRuinLadderTail Z n ⁻¹' A := by
      have hu : (n : WithTop ℕ).untopD 0 = n := rfl
      ext ω
      simp only [mem_inter_iff,mem_preimage,mem_ofPred_eq]
      constructor
      · rintro ⟨⟨hb,ha⟩,hn⟩
        exact ⟨⟨hb,hn⟩,by simpa only [insuranceRuinLadderStoppedTail,hn,hu] using ha⟩
      · rintro ⟨⟨hb,hn⟩,ha⟩
        exact ⟨⟨hb,by simpa only [insuranceRuinLadderStoppedTail,hn,hu] using ha⟩,hn⟩
    rw [hset]
    have hind := (insuranceRuinLadderTail_independent_history P Z hZ hi n).indepSet_of_measurableSet
      hBn (MeasurableSet.preimage hA (Measurable.of_comap_le le_rfl))
    calc
      _ = P (B ∩ {ω | τ ω = n}) * P (insuranceRuinLadderTail Z n ⁻¹' A) :=
        hind.measure_inter_eq_mul
      _ = _ := by rw [(insuranceRuinLadderTail_identDistrib P Z hZ hi heq n).measure_mem_eq hA]
  rw [insuranceRuinLadder_measure_partition P τ hτ.measurable' hfin _ (hBm.inter (hA.preimage hm))]
  simp_rw [hatom]
  rw [ENNReal.tsum_mul_right,← insuranceRuinLadder_measure_partition P τ hτ.measurable' hfin B hBm]

end ProSto.Poisson
