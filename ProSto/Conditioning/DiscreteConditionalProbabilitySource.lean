import ProSto.Conditioning.DiscretePositiveConditionalGeneratedSourceTheorem

/-! Actual conditional event probabilities in the discrete source formula,
ch-conditionnement.tex241–258. All ratios are zero on null atoms. The formula
is derived from the constructed positive candidate for the actual indicator. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace ProSto.Conditioning

def discreteConditionalEventProbability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (B : ℕ → Set Ω) (A : Set Ω) (ω : Ω) : ℝ≥0∞ :=
  ∑' n, (if μ (B n)=0 then 0 else μ (A ∩ B n)/μ (B n)) * (B n).indicator (fun _ => 1) ω

theorem discretePositiveCandidate_indicator_eq_eventProbability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : ℕ → Set Ω)
    (A : Set Ω) (hA : MeasurableSet A) :
    discretePositiveConditionalCandidate μ B (A.indicator (fun _ => 1)) =
      discreteConditionalEventProbability μ B A := by
  funext ω
  unfold discretePositiveConditionalCandidate discreteConditionalEventProbability
  apply tsum_congr
  intro n
  congr 1
  unfold discretePositiveAtomAverage
  split_ifs
  · rfl
  · rw [lintegral_indicator_const hA,one_mul,Measure.restrict_apply hA]

theorem discreteConditionalEventProbability_le_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ → Set Ω) (A : Set Ω)
    (hD : Pairwise fun i j => Disjoint (B i) (B j)) (ω : Ω) :
    discreteConditionalEventProbability μ B A ω ≤ 1 := by
  classical
  by_cases h : ∃ n, ω ∈ B n
  · obtain ⟨n,hn⟩ := h
    have he : discreteConditionalEventProbability μ B A ω =
        (if μ (B n)=0 then 0 else μ (A ∩ B n)/μ (B n)) := by
      unfold discreteConditionalEventProbability
      rw [tsum_eq_single n]
      · simp [hn]
      · intro k hk
        have hnot : ω ∉ B k := fun hh => Set.disjoint_left.mp (hD hk) hh hn
        simp [hnot]
    rw [he]
    split_ifs with hz
    · exact bot_le
    · calc
        μ (A ∩ B n)/μ (B n) ≤ μ (B n)/μ (B n) := by
          gcongr
          exact Set.inter_subset_right
        _ = 1 := ENNReal.div_self hz (measure_ne_top _ _)
  · have hz : discreteConditionalEventProbability μ B A ω=0 := by
      have hn (n : ℕ) : ω ∉ B n := fun hh => h ⟨n,hh⟩
      simp [discreteConditionalEventProbability,hn]
    rw [hz]
    exact bot_le

theorem discreteConditionalEventProbability_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ → Set Ω) (hB : ∀ n, MeasurableSet (B n))
    (hD : Pairwise fun i j => Disjoint (B i) (B j)) (hMass : (∑' n, μ (B n)) = 1)
    (A : Set Ω) (hA : MeasurableSet A) :
    ∫⁻ ω, discreteConditionalEventProbability μ B A ω ∂μ = μ A := by
  rw [← discretePositiveCandidate_indicator_eq_eventProbability μ B A hA]
  have h := discretePositiveConditionalCandidate_event_test μ B (A.indicator (fun _ => 1))
    hB hD hMass Set.univ MeasurableSet.univ
  simpa only [Measure.restrict_univ,lintegral_indicator_const hA,one_mul] using h

theorem discreteConditionalEventProbability_source_characterization
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ → Set Ω) (hB : ∀ n, MeasurableSet (B n))
    (hD : Pairwise fun i j => Disjoint (B i) (B j)) (hMass : (∑' n, μ (B n)) = 1)
    (A : Set Ω) (hA : MeasurableSet A) :
    ∃ hG : MeasurableSpace.generateFrom (Set.range B) ≤ mΩ,
      Measurable[MeasurableSpace.generateFrom (Set.range B)] (discreteConditionalEventProbability μ B A) ∧
      (discreteConditionalEventProbability μ B A =ᵐ[μ]
        sourcePositiveConditionalCandidate μ (MeasurableSpace.generateFrom (Set.range B)) hG
          (A.indicator (fun _ => 1)) (measurable_const.indicator hA)) ∧
      (∫⁻ ω, discreteConditionalEventProbability μ B A ω ∂μ = μ A) := by
  obtain ⟨hG,hm,ht,he,hmean⟩ := discrete_positive_conditional_generated_source_theorem μ B hB hD hMass
    (A.indicator (fun _ => 1)) (measurable_const.indicator hA)
  have hf := discretePositiveCandidate_indicator_eq_eventProbability μ B A hA
  rw [hf] at hm he
  exact ⟨hG,hm,he,discreteConditionalEventProbability_mean μ B hB hD hMass A hA⟩

end ProSto.Conditioning
