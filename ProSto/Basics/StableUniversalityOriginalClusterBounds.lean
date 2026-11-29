import ProSto.Basics.StableUniversalityOriginalSumEvents
import ProSto.Basics.StableUniversalityOneLargeEvent
import ProSto.Basics.StableUniversalitySmallSumProbability
import ProSto.Basics.StableUniversalityRareEventPowers

/-! Two fixed-positive-mass clusters are DERIVED for actual iid sums of the
primitive law. No cluster, remainder, tightness or target-limit premise occurs. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
namespace ProSto.Basics
variable {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)

lemma stableUniversality_no_large_cluster_subset (k n : ℕ) (r : ℝ) :
    stableUniversalityNoLargeEvent X k n⊆
      {ω | |stableUniversalityOriginalSum X n ω|≤r} ∪ {ω | r < |stableUniversalitySmallSum X k n ω|} := by
  intro ω hω
  by_cases hb : r < |stableUniversalitySmallSum X k n ω|
  · exact Or.inr hb
  · exact Or.inl (by
      change |stableUniversalityOriginalSum X n ω|≤r
      rw [stableUniversalityOriginalSum_no_large X hω]
      exact le_of_not_gt hb)

lemma stableUniversality_one_large_cluster_subset (k n : ℕ) (r : ℝ) :
    stableUniversalityOneLargeEvent X k n⊆
      {ω | |stableUniversalityOriginalSum X n ω-stableUniversalityAtom k|≤r} ∪
        {ω | r < |stableUniversalitySmallSum X k n ω|} := by
  intro ω hω
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hω
  by_cases hb : r < |stableUniversalitySmallSum X k n ω|
  · exact Or.inr hb
  · exact Or.inl (by
      change |stableUniversalityOriginalSum X n ω-stableUniversalityAtom k|≤r
      rw [stableUniversalityOriginalSum_single X j hj,add_sub_cancel_right]
      exact le_of_not_gt hb)

def stableUniversalityClusterMass : ℝ := Real.exp (-1)/8

lemma stableUniversalityClusterMass_pos : 0<stableUniversalityClusterMass := by
  unfold stableUniversalityClusterMass
  positivity

lemma stableUniversalityOriginalSum_cluster_bounds
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : ∀ i, Measurable (X i))
    (hi : iIndepFun X P) (hl : ∀ i, HasLaw (X i) stableUniversalityLacunaryLaw P) :
    (∀ᶠ k : ℕ in atTop, stableUniversalityClusterMass≤P.real {ω |
      |stableUniversalityOriginalSum X (stableUniversalitySampleSize (k+1)) ω|≤
        stableUniversalityAtom (k+1)/((k : ℝ)+1)}) ∧
    (∀ᶠ k : ℕ in atTop, stableUniversalityClusterMass≤P.real {ω |
      |stableUniversalityOriginalSum X (stableUniversalitySampleSize (k+1)) ω-stableUniversalityAtom (k+1)|≤
        stableUniversalityAtom (k+1)/((k : ℝ)+1)}) := by
  have hb := stableUniversalitySmallSum_bad_probability_tendsto P X hi hl
  have hz := (stableUniversality_no_large_power_limit.comp (tendsto_add_atTop_nat 1)).sub hb
  have ho := (stableUniversality_one_positive_probability_limit.comp (tendsto_add_atTop_nat 1)).sub hb
  have hδ0 : stableUniversalityClusterMass<Real.exp (-1)-0 := by
    unfold stableUniversalityClusterMass
    linarith [Real.exp_pos (-1)]
  have hδ1 : stableUniversalityClusterMass<Real.exp (-1)/2-0 := by
    unfold stableUniversalityClusterMass
    linarith [Real.exp_pos (-1)]
  constructor
  · filter_upwards [hz.eventually (lt_mem_nhds hδ0)] with k hk
    have h := measureReal_mono (μ := P) (stableUniversality_no_large_cluster_subset X (k+1)
      (stableUniversalitySampleSize (k+1)) (stableUniversalityAtom (k+1)/((k : ℝ)+1)))
    have hu := measureReal_union_le (μ := P) {ω | |stableUniversalityOriginalSum X (stableUniversalitySampleSize (k+1)) ω|≤
      stableUniversalityAtom (k+1)/((k : ℝ)+1)}
      {ω | stableUniversalityAtom (k+1)/((k : ℝ)+1) <
        |stableUniversalitySmallSum X (k+1) (stableUniversalitySampleSize (k+1)) ω|}
    rw [stableUniversalityNoLargeEvent_probability P X hi hl] at h
    dsimp only [Function.comp_def,Pi.sub_apply] at hk
    linarith
  · filter_upwards [ho.eventually (lt_mem_nhds hδ1)] with k hk
    have h := measureReal_mono (μ := P) (stableUniversality_one_large_cluster_subset X (k+1)
      (stableUniversalitySampleSize (k+1)) (stableUniversalityAtom (k+1)/((k : ℝ)+1)))
    have hu := measureReal_union_le (μ := P) {ω | |stableUniversalityOriginalSum X (stableUniversalitySampleSize (k+1)) ω-
      stableUniversalityAtom (k+1)|≤stableUniversalityAtom (k+1)/((k : ℝ)+1)}
      {ω | stableUniversalityAtom (k+1)/((k : ℝ)+1) <
        |stableUniversalitySmallSum X (k+1) (stableUniversalitySampleSize (k+1)) ω|}
    rw [stableUniversalityOneLargeEvent_probability X P hm hi hl] at h
    dsimp only [Function.comp_def,Pi.sub_apply] at hk
    linarith

end ProSto.Basics
