import ProSto.Markov.ActualSingletonReturnGaps

/-! Literal source `ergoret` counting convention: visits before n include
time zero. Derive the two adjacent actual-return bounds and divergence of
the occupation count, on paths with all singleton returns finite. -/
open MeasureTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

def singletonVisitCount (x : E) (ω : ℕ → E) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if ω k = x then 1 else 0

theorem singletonVisitCount_succ (x : E) (ω : ℕ → E) (n : ℕ) :
    singletonVisitCount x ω (n+1) =
      (if ω 0 = x then 1 else 0) + positiveSetVisitCount {x} ω n := by
  simp only [singletonVisitCount, Finset.sum_range_succ']
  rw [positiveSetVisitCount, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [Set.mem_singleton_iff]
  omega

theorem singletonVisitCount_eq_one_add (x : E) (ω : ℕ → E)
    (hzero : ω 0 = x) (n : ℕ) (hn : 0 < n) :
    singletonVisitCount x ω n = 1 + positiveSetVisitCount {x} ω (n-1) := by
  have he : n = (n-1)+1 := by omega
  conv_lhs => rw [he, singletonVisitCount_succ]
  simp only [hzero, ite_true]

theorem singletonVisitCount_monotone (x : E) (ω : ℕ → E) :
    Monotone (singletonVisitCount x ω) := by
  intro n m hnm
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hnm)

/-- The original two adjacent-epoch inequalities, including the source's
strict lower inequality and its inclusive upper inequality. -/
theorem singletonVisitCount_actualReturn_bounds (x : E) (ω : ℕ → E)
    (hzero : ω 0 = x)
    (hgood : ∀ k, ∃ t, actualSuccessiveSetReturn {x} k ω = some t)
    (n : ℕ) (hn : 0 < n) :
    singletonReturnNat x (singletonVisitCount x ω n - 1) ω < n ∧
      n ≤ singletonReturnNat x (singletonVisitCount x ω n) ω := by
  have hc := singletonVisitCount_eq_one_add x ω hzero n hn
  obtain ⟨s, hs⟩ := hgood (singletonVisitCount x ω n - 1)
  obtain ⟨t, ht⟩ := hgood (singletonVisitCount x ω n)
  rw [singletonReturnNat_of_some x _ s ω hs, singletonReturnNat_of_some x _ t ω ht]
  constructor
  · have hh := (actualSuccessiveSetReturnTime_le_iff ({x} : Set E)
      (singletonVisitCount x ω n - 1) (n-1) ω).mpr (by omega)
    simp only [actualSuccessiveSetReturnTime, hs] at hh
    have hsn : s ≤ n-1 := by exact_mod_cast hh
    omega
  · by_contra hnt
    have hh : actualSuccessiveSetReturnTime ({x} : Set E)
        (singletonVisitCount x ω n) ω ≤ ((n-1 : ℕ) : WithTop ℕ) := by
      simp only [actualSuccessiveSetReturnTime, ht]
      exact_mod_cast (show t ≤ n-1 by omega)
    have hcount := (actualSuccessiveSetReturnTime_le_iff ({x} : Set E)
      (singletonVisitCount x ω n) (n-1) ω).mp hh
    omega

/-- All actual returns finite force the original pre-n visit count to diverge. -/
theorem singletonVisitCount_tendsto_atTop (x : E) (ω : ℕ → E)
    (hzero : ω 0 = x)
    (hgood : ∀ k, ∃ t, actualSuccessiveSetReturn {x} k ω = some t) :
    Tendsto (singletonVisitCount x ω) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  obtain ⟨t, ht⟩ := hgood k
  have hs := (actualSuccessiveSetReturn_spec ({x} : Set E) k t ω ht).1
  have hc := singletonVisitCount_eq_one_add x ω hzero (t+1) (by omega)
  simp only [Nat.add_sub_cancel] at hc
  have hk : k ≤ singletonVisitCount x ω (t+1) := by omega
  filter_upwards [eventually_ge_atTop (t+1)] with n hn
  exact hk.trans (singletonVisitCount_monotone x ω hn)

end ProSto.Markov
