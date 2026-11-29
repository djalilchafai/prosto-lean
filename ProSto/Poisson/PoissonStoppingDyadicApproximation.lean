import ProSto.Poisson.PoissonStoppingDyadicCells

/-! Source `strong:markov:pp`: genuine countably valued stopping times
approximating an arbitrary possibly infinite stopping time from above. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

def poissonStoppingDyadic {Ω : Type*} (T : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if T ω = ∞ then ∞ else (poissonDyadicUpper n (T ω).toNNReal : ℝ≥0∞)

theorem poissonStoppingDyadic_finite_iff {Ω : Type*} (T : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    poissonStoppingDyadic T n ω < ∞ ↔ T ω < ∞ := by
  classical
  by_cases h : T ω = ∞ <;> simp [poissonStoppingDyadic, h, lt_top_iff_ne_top]

theorem poissonStoppingDyadic_le {Ω : Type*} (T : Ω → ℝ≥0∞) (n : ℕ) :
    T ≤ poissonStoppingDyadic T n := by
  intro ω
  by_cases h : T ω = ∞
  · simp [poissonStoppingDyadic, h]
  · rw [poissonStoppingDyadic, ite_eq_right h, ← ENNReal.coe_toNNReal h]
    exact ENNReal.coe_le_coe.mpr (poissonDyadicUpper_gt n (T ω).toNNReal).le

theorem poissonStoppingDyadic_on_cell {Ω : Type*} (T : Ω → ℝ≥0∞) (n k : ℕ)
    (ω : Ω) (hω : ω ∈ poissonStoppingDyadicCell T n k) :
    poissonStoppingDyadic T n ω = (poissonDyadicTime n (k+1) : ℝ≥0∞) := by
  classical
  have hn : T ω ≠ ∞ := ne_top_of_lt hω.2
  have he : ((T ω).toNNReal : ℝ≥0∞) = T ω := ENNReal.coe_toNNReal hn
  have hcell : (k : ℝ≥0)/2^n ≤ (T ω).toNNReal ∧
      (T ω).toNNReal < ((k+1 : ℕ) : ℝ≥0)/2^n := by
    constructor
    · exact ENNReal.coe_le_coe.mp (he.symm ▸ hω.1)
    · exact ENNReal.coe_lt_coe.mp (he.symm ▸ hω.2)
  have hf := (poissonDyadicUpper_cell n k (T ω).toNNReal).mpr hcell
  simp only [poissonStoppingDyadic, ite_eq_right hn, poissonDyadicUpper, hf, poissonDyadicTime]

theorem poissonStoppingDyadic_tendsto_finite {Ω : Type*} (T : Ω → ℝ≥0∞) (ω : Ω)
    (hω : T ω < ∞) :
    Filter.Tendsto (fun n => (poissonStoppingDyadic T n ω).toNNReal) Filter.atTop (𝓝 (T ω).toNNReal) := by
  simpa only [poissonStoppingDyadic, ite_eq_right hω.ne, ENNReal.toNNReal_coe] using
    poissonDyadicUpper_tendsto (T ω).toNNReal

theorem poissonStoppingDyadic_isStoppingTime
    {Ω : Type*} [m : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 m)
    (T : Ω → ℝ≥0∞) (hT : IsStoppingTime ℱ T) (n : ℕ) :
    IsStoppingTime ℱ (poissonStoppingDyadic T n) := by
  intro s
  change MeasurableSet[ℱ s] {ω | poissonStoppingDyadic T n ω ≤ (s : ℝ≥0∞)}
  have he : {ω | poissonStoppingDyadic T n ω ≤ (s : ℝ≥0∞)} =
      ⋃ k : {k : ℕ // poissonDyadicTime n (k+1) ≤ s}, poissonStoppingDyadicCell T n k.val := by
    ext ω
    constructor
    · intro h
      change poissonStoppingDyadic T n ω ≤ (s : ℝ≥0∞) at h
      have hf : T ω < ∞ := (poissonStoppingDyadic_finite_iff T n ω).mp
        (h.trans_lt ENNReal.coe_lt_top)
      have hmem : ω ∈ ⋃ k : ℕ, poissonStoppingDyadicCell T n k := by
        rw [poissonStoppingDyadicCell_union]
        exact hf
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
      have hbound : poissonDyadicTime n (k+1) ≤ s := by
        rw [poissonStoppingDyadic_on_cell T n k ω hk] at h
        exact ENNReal.coe_le_coe.mp h
      exact Set.mem_iUnion.mpr ⟨⟨k, hbound⟩, hk⟩
    · intro h
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
      change poissonStoppingDyadic T n ω ≤ (s : ℝ≥0∞)
      rw [poissonStoppingDyadic_on_cell T n k.val ω hk]
      exact ENNReal.coe_le_coe.mpr k.prop
  rw [he]
  apply MeasurableSet.iUnion
  intro k
  apply ℱ.mono k.prop
  simpa only [Set.univ_inter] using poissonStoppingDyadicCell_past ℱ T hT Set.univ
    MeasurableSet.univ n k.val

end ProSto.Poisson
