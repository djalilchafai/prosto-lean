import Mathlib

/-! The literal polygonal random walk in the Donsker remark
`ch-brownien.tex:168–193`. Lean's coordinate `x k` denotes the printed
`X_{k+1}`, so the sum over `range floor(t)` is exactly `X₁+⋯+X_floor(t)`.
This deterministic stage imposes no stochastic or moment hypotheses. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Brownian

def donskerPolygonal (x : ℕ → ℝ) (t : ℝ≥0) : ℝ :=
  (∑ k ∈ Finset.range ⌊(t : ℝ)⌋₊, x k) +
    ((t : ℝ) - ⌊(t : ℝ)⌋₊) * x ⌊(t : ℝ)⌋₊

theorem donskerPolygonal_nat (x : ℕ → ℝ) (k : ℕ) :
    donskerPolygonal x k = ∑ i ∈ Finset.range k, x i := by
  simp [donskerPolygonal]

theorem donskerPolygonal_on_grid_interval (x : ℕ → ℝ) (k : ℕ) (t : ℝ≥0)
    (hlo : (k : ℝ≥0) ≤ t) (hhi : t ≤ (k : ℝ≥0) + 1) :
    donskerPolygonal x t = (∑ i ∈ Finset.range k, x i) + ((t : ℝ) - k) * x k := by
  by_cases ht : t = (k : ℝ≥0) + 1
  · subst t
    have hc : (k : ℝ≥0) + 1 = ((k+1 : ℕ) : ℝ≥0) := by simp
    rw [hc, donskerPolygonal_nat, Finset.sum_range_succ]
    push_cast
    ring
  · have hlt : (t : ℝ) < (k : ℝ) + 1 := by exact_mod_cast lt_of_le_of_ne hhi ht
    have hf : ⌊(t : ℝ)⌋₊ = k := (Nat.floor_eq_iff t.2).mpr ⟨by exact_mod_cast hlo, hlt⟩
    simp only [donskerPolygonal, hf]

theorem donsker_grid_locallyFinite :
    LocallyFinite (fun k : ℕ => Icc (k : ℝ≥0) ((k : ℝ≥0)+1)) := by
  intro t
  refine ⟨Iio (t+1), Iio_mem_nhds (by simp), ?_⟩
  apply (Finset.finite_toSet (Finset.range (⌈(t : ℝ) + 1⌉₊ + 1))).subset
  rintro k ⟨s, hs, ht⟩
  simp only [Finset.mem_coe, Finset.mem_range]
  have hk : (k : ℝ) < (t : ℝ)+1 := by exact_mod_cast hs.1.trans_lt ht
  have hc : (t : ℝ)+1 ≤ (⌈(t : ℝ)+1⌉₊ : ℝ) := Nat.le_ceil _
  exact Nat.lt_succ_of_le (by exact_mod_cast hk.le.trans hc)

theorem donskerPolygonal_continuous (x : ℕ → ℝ) : Continuous (donskerPolygonal x) := by
  apply donsker_grid_locallyFinite.continuous
  · ext t
    simp only [mem_iUnion, mem_Icc, mem_univ, iff_true]
    refine ⟨⌊(t : ℝ)⌋₊, ?_, ?_⟩
    · exact_mod_cast Nat.floor_le t.2
    · exact_mod_cast (Nat.lt_floor_add_one (t : ℝ)).le
  · intro k
    exact isClosed_Icc
  · intro k
    apply ContinuousOn.congr
      (show ContinuousOn (fun t : ℝ≥0 => (∑ i ∈ Finset.range k, x i) +
        ((t : ℝ) - k) * x k) (Icc (k : ℝ≥0) ((k : ℝ≥0)+1)) from
        (continuous_const.add ((NNReal.continuous_coe.sub continuous_const).mul continuous_const)).continuousOn)
    intro t ht
    exact donskerPolygonal_on_grid_interval x k t ht.1 ht.2

end ProSto.Brownian
