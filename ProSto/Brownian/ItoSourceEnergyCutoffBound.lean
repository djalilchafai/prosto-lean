import ProSto.Brownian.ItoSourceEnergyCutoffDomain

/-! Actual energy cutoff bounds are derived pathwise by compactness of
continuous energy sublevel sets, and then integrated on the original
probability space. Neither finite input moments nor a stopping identity
is supplied. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma sourceItoEnergyCutoff_pathwise_bound (H : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hc : IsCadlag (fun t => H t ω)) (c : ℝ≥0∞) (T : ℝ≥0) :
    itoSourcePathwiseEnergy (sourceItoEnergyCutoff H c) T ω ≤ c := by
  have hA : Continuous (fun t : ℝ≥0 => sourceItoLocalEnergy H t ω) := by
    have he : (fun t : ℝ≥0 => sourceItoLocalEnergy H t ω) =
        (fun t : ℝ≥0 => ∫⁻ r in Ioc 0 (t : ℝ), ENNReal.ofReal ((H (Real.toNNReal r) ω)^2)) :=
      funext (fun t => sourceItoLocalEnergy_eq_pathwiseEnergy H ω hc t)
    rw [he]
    exact itoSource_cadlag_extended_energy_continuous (fun t => H t ω) hc
  let S : Set ℝ≥0 := Icc 0 T ∩ {t | sourceItoLocalEnergy H t ω ≤ c}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le hA continuous_const)
  have hz : (0 : ℝ≥0) ∈ S := ⟨⟨bot_le,bot_le⟩,by change sourceItoLocalEnergy H 0 ω ≤ c; rw [sourceItoLocalEnergy_zero]; exact bot_le⟩
  obtain ⟨τ,hτ⟩ := hS.exists_isGreatest ⟨0,hz⟩
  calc
    _ ≤ itoSourcePathwiseEnergy H τ ω := by
      unfold itoSourcePathwiseEnergy
      rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
      apply lintegral_mono
      intro r
      by_cases hr : r ∈ Ioc (0 : ℝ) (T : ℝ)
      · rw [Set.indicator_of_mem hr]
        by_cases he : sourceItoLocalEnergy H (Real.toNNReal r) ω < c
        · have hmem : Real.toNNReal r ∈ S :=
            ⟨⟨bot_le,Real.toNNReal_le_iff_le_coe.mpr hr.2⟩,he.le⟩
          have hrt : r ∈ Ioc (0 : ℝ) (τ : ℝ) := by
            refine ⟨hr.1,?_⟩
            have hs := hτ.2 hmem
            have hcoe : (Real.toNNReal r : ℝ)=r := Real.coe_toNNReal r hr.1.le
            exact hcoe ▸ (show (Real.toNNReal r : ℝ) ≤ (τ : ℝ) from hs)
          simp only [sourceItoEnergyCutoff,ite_eq_left he,Set.indicator_of_mem hrt]
          exact le_rfl
        · simp only [sourceItoEnergyCutoff,ite_eq_right he,zero_pow (by norm_num : (2 : ℕ) ≠ 0),ENNReal.ofReal_zero]
          exact bot_le
      · rw [Set.indicator_of_notMem hr]
        exact bot_le
    _ = sourceItoLocalEnergy H τ ω := (sourceItoLocalEnergy_eq_pathwiseEnergy H ω hc τ).symm
    _ ≤ c := hτ.1.2

lemma sourceItoEnergyCutoff_expectedEnergy_le
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) (c : ℝ≥0∞) (T : ℝ≥0) :
    itoSourceExpectedEnergy P (sourceItoEnergyCutoff H c) T ≤ c := by
  have hK := sourceItoEnergyCutoff_adapted F H hH c
  have hKc := sourceItoEnergyCutoff_cadlag_ae P H hc c
  rw [itoSourceExpectedEnergy_eq_expectation P _ (fun t => (hK t).mono (F.le t) le_rfl) hKc T]
  calc
    _ ≤ ∫⁻ _ : Ω, c ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hc] with ω hω
      exact sourceItoEnergyCutoff_pathwise_bound H ω hω c T
    _ = c := by simp

lemma sourceItoEnergyCutoff_locallyFiniteExpectedEnergy
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) {c : ℝ≥0∞} (hcfin : c < ∞) :
    ItoSourceLocallyFiniteExpectedEnergy P (sourceItoEnergyCutoff H c) :=
  fun T => (sourceItoEnergyCutoff_expectedEnergy_le P F H hH hc c T).trans_lt hcfin

end
end ProSto.Brownian
