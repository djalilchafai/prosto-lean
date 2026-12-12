import ProSto.Basics.StableLevyFutureSumPastIndependence

/-! Actual finite partial sums and their first-exit events are measurable
in the raw increment-history filtration, without completing that filtration. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Martingales

def stableLevyPartialSum {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, X i ω

theorem stableLevyPartialSum_stronglyAdapted {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) :
    StronglyAdapted (simpleWalkIncrementFiltration X hm) (stableLevyPartialSum X) := by
  intro n
  have hH : Measurable[simpleWalkIncrementFiltration X hm n] (simpleWalkIncrementHistory X n) := by
    change Measurable[simpleWalkPastSigma (simpleWalkIncrementHistory X n)] _
    rw [simpleWalkPastSigma_eq_comap]
    exact comap_measurable _
  have hs : Measurable[simpleWalkIncrementFiltration X hm n]
      (fun ω => ∑ j : Fin n, simpleWalkIncrementHistory X n ω j) :=
    Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp hH)
  have he : (fun ω => ∑ j : Fin n, simpleWalkIncrementHistory X n ω j) = stableLevyPartialSum X n := by
    funext ω
    exact (Finset.sum_range (fun i => X i ω)).symm
  rw [he] at hs
  exact hs.stronglyMeasurable

def stableLevyFirstExitEvent {Ω : Type*} (X : ℕ → Ω → ℝ) (R : ℝ) (j : ℕ) : Set Ω :=
  {ω | R < |stableLevyPartialSum X j ω| ∧ ∀ i, i < j → |stableLevyPartialSum X i ω| ≤ R}

theorem stableLevyFirstExitEvent_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (R : ℝ) (j : ℕ) :
    MeasurableSet[simpleWalkIncrementFiltration X hm j] (stableLevyFirstExitEvent X R j) := by
  let F := simpleWalkIncrementFiltration X hm
  have ha : StronglyAdapted F (stableLevyPartialSum X) := stableLevyPartialSum_stronglyAdapted X hm
  let : MeasurableSpace Ω := F j
  change MeasurableSet ({ω | R < |stableLevyPartialSum X j ω|} ∩
    {ω | ∀ i, i < j → |stableLevyPartialSum X i ω| ≤ R})
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_const (ha j).measurable.abs
  · change MeasurableSet {ω | ∀ i, i < j → |stableLevyPartialSum X i ω| ≤ R}
    simp only [← Set.iInter_ofPred]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro hij
    exact measurableSet_le (((ha i).mono (F.mono hij.le)).measurable.abs) measurable_const

end ProSto.Basics
