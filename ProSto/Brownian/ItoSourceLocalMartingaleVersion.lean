import ProSto.Brownian.ItoSourceEnergyLocalizingTimes
import ProSto.Brownian.ItoSourceContinuousStoppedMartingale

/-! The local integral has an indistinguishable continuous version which
is a local martingale in the explicitly null-augmented filtration, on the
same original probability space. The original raw construction remains
adapted to the original filtration. No ambient completeness is imposed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section

theorem sourceIto_local_martingale_version_exists
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (H : ℝ≥0 → Ω → ℝ) (hH : Adapted F H)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω)) :
    ∃ J : SourceItoCutoffFamily hB j H hH hc, ∃ A G : ℝ≥0 → Ω → ℝ,
      StronglyAdapted (brownianNullAugmentedFiltration P F) A ∧
      (∀ ω, Continuous (fun t => A t ω)) ∧ (∀ ω, Monotone (fun t => A t ω)) ∧
      (∀ ω, A 0 ω=0) ∧
      (∀ᵐ ω ∂P, ∀ t, ENNReal.ofReal (A t ω)=sourceItoLocalEnergy H t ω) ∧
      StronglyAdapted (brownianNullAugmentedFiltration P F) G ∧
      (∀ ω, Continuous (fun t => G t ω)) ∧ (∀ ω, G 0 ω=0) ∧
      (∀ᵐ ω ∂P, ∀ t, G t ω=J.localProcess t ω) ∧
      (∀ n, IsStoppingTime (brownianNullAugmentedFiltration P F) (sourceItoEnergyLocalizer A n)) ∧
      (∀ ω, Monotone (fun n => sourceItoEnergyLocalizer A n ω)) ∧
      (∀ ω, Tendsto (fun n => sourceItoEnergyLocalizer A n ω) atTop (𝓝 ∞)) ∧
      (∀ n, Martingale (MeasureTheory.stoppedProcess G (sourceItoEnergyLocalizer A n))
        (brownianNullAugmentedFiltration P F) P) ∧
      (∀ n ω, sourceItoEnergyLocalizer A n ω ≤ (((n : ℝ≥0)+1) : ℝ≥0∞)) := by
  classical
  obtain ⟨J⟩ := sourceItoCutoffFamily_exists hB j H hH hc
  obtain ⟨A,hAA,hAC,hAM,hA0,hAgreeA⟩ := sourceIto_localizing_energy_clock_exists P F H hH hc
  let F' := brownianNullAugmentedFiltration P F
  have hJC : ∀ᵐ ω ∂P, ∀ n, Continuous (fun t => J.process n t ω) :=
    ae_all_iff.mpr J.continuous_ae
  have hgoodAE := J.localProcess_continuous_ae.and
    (hJC.and (J.localProcess_agrees_simultaneously.and hAgreeA))
  obtain ⟨N,hsub,hN,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hgoodAE)
  let C : Set Ω := Nᶜ
  have hC : MeasurableSet C := hN.compl
  have hCAE : ∀ᵐ ω ∂P, ω ∈ C := by
    apply ae_iff.mpr
    have he : {ω : Ω | ¬ ω ∈ C}=N := by ext ω; simp only [C,mem_compl_iff,not_not,mem_ofPred_eq]
    rw [he]
    exact hnull
  have hgood (ω : Ω) (hω : ω ∈ C) :
      Continuous (fun t => J.localProcess t ω) ∧
      (∀ n, Continuous (fun t => J.process n t ω)) ∧
      (∀ n t, sourceItoLocalEnergy H t ω < ((n+1 : ℕ) : ℝ≥0∞) → J.localProcess t ω=J.process n t ω) ∧
      (∀ t, ENNReal.ofReal (A t ω)=sourceItoLocalEnergy H t ω) := by
    by_contra hb
    exact hω (hsub hb)
  have hC0 : MeasurableSet[F' 0] C := by
    refine ⟨hC,univ,MeasurableSet.univ,?_⟩
    filter_upwards [hCAE] with ω hω
    simp only [hω,mem_univ]
  let G (t : ℝ≥0) (ω : Ω) : ℝ := if ω ∈ C then J.localProcess t ω else 0
  let K (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := if ω ∈ C then J.process n t ω else 0
  have hGA : StronglyAdapted F' G := by
    intro t
    have hCt := F'.mono (bot_le : (0 : ℝ≥0) ≤ t) C hC0
    have hg := (J.localProcess_adapted t).mono (brownianNullAugmentedFiltration_base_le P F t)
    exact (hg.measurable.ite hCt measurable_const).stronglyMeasurable
  have hKA (n : ℕ) : StronglyAdapted F' (K n) := by
    intro t
    have hCt := F'.mono (bot_le : (0 : ℝ≥0) ≤ t) C hC0
    have hk := (J.adapted n t).mono (brownianNullAugmentedFiltration_base_le P F t)
    exact (hk.measurable.ite hCt measurable_const).stronglyMeasurable
  have hGC (ω : Ω) : Continuous (fun t => G t ω) := by
    by_cases hω : ω ∈ C
    · simpa only [G,ite_eq_left hω] using (hgood ω hω).1
    · simpa only [G,ite_eq_right hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  have hKC (n : ℕ) (ω : Ω) : Continuous (fun t => K n t ω) := by
    by_cases hω : ω ∈ C
    · simpa only [K,ite_eq_left hω] using (hgood ω hω).2.1 n
    · simpa only [K,ite_eq_right hω] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
  have hKM (n : ℕ) : Martingale (K n) F' P := by
    apply (brownianNullAugmentedFiltration_martingale P F (J.process n) (J.martingale n)).congr (hKA n)
    intro t
    filter_upwards [hCAE] with ω hω
    simp only [K,ite_eq_left hω]
  have hStopped (n : ℕ) : MeasureTheory.stoppedProcess G (sourceItoEnergyLocalizer A n)=
      MeasureTheory.stoppedProcess (K (n+1)) (sourceItoEnergyLocalizer A n) := by
    funext t ω
    rw [sourceIto_stoppedProcess_apply,sourceIto_stoppedProcess_apply]
    by_cases hω : ω ∈ C
    · let u := (min (sourceItoEnergyLocalizer A n ω) (t : ℝ≥0∞)).toNNReal
      have hτfin : sourceItoEnergyLocalizer A n ω ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top (sourceItoEnergyLocalizer_bound A n ω)
      have humin : min (sourceItoEnergyLocalizer A n ω) (t : ℝ≥0∞) ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
      have hu : u ≤ (sourceItoEnergyLocalizer A n ω).toNNReal := by
        exact ENNReal.coe_le_coe.mp ((ENNReal.coe_toNNReal humin).trans_le
          ((min_le_left _ _).trans_eq (ENNReal.coe_toNNReal hτfin).symm))
      have hb : A u ω ≤ (n : ℝ)+1 :=
        (hAM ω hu).trans (sourceItoEnergyLocalizer_energy_bound A hAC hAM hA0 n ω)
      have he : sourceItoLocalEnergy H u ω < (((n+1)+1 : ℕ) : ℝ≥0∞) := by
        rw [← (hgood ω hω).2.2.2 u]
        have hi : ENNReal.ofReal (A u ω) ≤ ENNReal.ofReal ((n : ℝ)+1) := ENNReal.ofReal_le_ofReal hb
        have hj : ENNReal.ofReal ((n : ℝ)+1) < (((n+1)+1 : ℕ) : ℝ≥0∞) := by
          norm_cast
          exact_mod_cast (by omega : n+1 < (n+1)+1)
        exact hi.trans_lt hj
      change (if ω ∈ C then J.localProcess u ω else 0)=(if ω ∈ C then J.process (n+1) u ω else 0)
      simp only [ite_eq_left hω]
      exact (hgood ω hω).2.2.1 (n+1) u he
    · simp only [G,K,ite_eq_right hω]
  refine ⟨J,A,G,hAA,hAC,hAM,hA0,hAgreeA,hGA,hGC,?_,?_,?_,?_,?_,?_,?_⟩
  · intro ω
    simp only [G,J.localProcess_zero,ite_self]
  · filter_upwards [hCAE] with ω hω t
    simp only [G,ite_eq_left hω]
  · exact sourceItoEnergyLocalizer_isStoppingTime F' A hAA hAC
  · exact sourceItoEnergyLocalizer_monotone A hAC hA0
  · exact sourceItoEnergyLocalizer_tendsto_top A hAC hAM
  · intro n
    rw [hStopped n]
    exact itoSource_continuous_stopped_martingale P F' (K (n+1)) (hKM (n+1)) (hKC (n+1))
      (sourceItoEnergyLocalizer A n) (sourceItoEnergyLocalizer_isStoppingTime F' A hAA hAC n)
  · exact sourceItoEnergyLocalizer_bound A

end
end ProSto.Brownian
