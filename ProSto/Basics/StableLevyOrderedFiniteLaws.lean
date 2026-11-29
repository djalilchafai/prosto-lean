import ProSto.Basics.StableLevyFiniteCumulativeVectors

/-! Actual finite-dimensional stable process laws at ordered observation
times, constructed from independent increments. Repeated times produce
actual zero-length increment laws. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyOrderedIncrementLaw {k : ℕ} (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : Fin (k+1) → ℝ≥0) :
    Measure (Fin k → ℝ) := stableLevyFiniteIncrementLaw α p hα hα2 hp0 hp1
      (fun i => u i.succ-u i.castSucc)

def stableLevyOrderedValueLaw {k : ℕ} (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : Fin (k+1) → ℝ≥0) :
    Measure (Fin (k+1) → ℝ) :=
  (stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 u).map stableLevyCumulativeVector

instance stableLevyOrderedIncrementLaw_probability {k : ℕ} (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : Fin (k+1) → ℝ≥0) :
    IsProbabilityMeasure (stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 u) := by
  unfold stableLevyOrderedIncrementLaw
  infer_instance

instance stableLevyOrderedValueLaw_probability {k : ℕ} (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : Fin (k+1) → ℝ≥0) :
    IsProbabilityMeasure (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 u) := by
  unfold stableLevyOrderedValueLaw
  infer_instance

theorem stableLevyCumulativeIndices_eq_zero_block {k : ℕ} (j : Fin (k+1)) :
    stableLevyCumulativeIndices j = stableLevyBlockIndices 0 j := by
  ext i
  simp [stableLevyCumulativeIndices,stableLevyBlockIndices]

theorem stableLevyOrderedValueLaw_eval {k : ℕ} (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : Fin (k+1) → ℝ≥0) (hu : Monotone u) (j : Fin (k+1)) :
    (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 u).map (fun x => x j) =
      stableLevyProcessMarginal α p hα hα2 hp0 hp1 (u j-u 0) := by
  let r : Fin k → ℝ≥0 := fun i => u i.succ-u i.castSucc
  have hi := stableLevyFiniteIncrementLaw_independent α p hα hα2 hp0 hp1 r
  have hl := stableLevy_independent_finset_sum_hasLaw
    (stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 u) (fun i (x : Fin k → ℝ) => x i)
    (fun i => measurable_pi_apply i) hi α p hα hα2 hp0 hp1 r
    (stableLevyFiniteIncrementLaw_eval α p hα hα2 hp0 hp1 r) (stableLevyCumulativeIndices j)
  have he : (∑ i ∈ stableLevyCumulativeIndices j, r i) = u j-u 0 := by
    rw [stableLevyCumulativeIndices_eq_zero_block]
    exact stableLevy_block_gap_sum u hu 0 j (Fin.zero_le j)
  rw [he] at hl
  rw [stableLevyOrderedValueLaw,Measure.map_map (measurable_pi_apply j)
    (stableLevyCumulativeVector_continuous k).measurable]
  exact hl.map_eq

theorem stableLevyOrderedValueLaw_increment_vector {k : ℕ} (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : Fin (k+1) → ℝ≥0) :
    (stableLevyOrderedValueLaw α p hα hα2 hp0 hp1 u).map
      (fun x => fun i : Fin k => x i.succ-x i.castSucc) =
        stableLevyOrderedIncrementLaw α p hα hα2 hp0 hp1 u := by
  rw [stableLevyOrderedValueLaw,Measure.map_map (by fun_prop)
    (stableLevyCumulativeVector_continuous k).measurable]
  have he : (fun x : Fin (k+1) → ℝ => fun i : Fin k => x i.succ-x i.castSucc) ∘
      stableLevyCumulativeVector = id := by
    funext z i
    change stableLevyCumulativeVector z i.succ-stableLevyCumulativeVector z i.castSucc = z i
    rw [stableLevyCumulativeVector_succ]
    ring
  rw [he,Measure.map_id]

end ProSto.Basics
