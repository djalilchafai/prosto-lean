import ProSto.Poisson.PoissonStoppingDyadicApproximation

/-! The dyadic upper times and their bounded clippings have countable range,
as used for the source measurability proof of N_T. -/
open Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonStoppingDyadic_countable_range {Ω : Type*} (T : Ω → ℝ≥0∞) (n : ℕ) :
    (Set.range (poissonStoppingDyadic T n)).Countable := by
  apply ((Set.countable_singleton ∞).union (Set.countable_range
    (fun k : ℕ => (poissonDyadicTime n (k+1) : ℝ≥0∞)))).mono
  rintro _ ⟨ω, rfl⟩
  by_cases h : T ω = ∞
  · exact Or.inl (by simp [poissonStoppingDyadic, h])
  · have hf : T ω < ∞ := lt_top_iff_ne_top.mpr h
    have hm : ω ∈ ⋃ k : ℕ, poissonStoppingDyadicCell T n k := by
      rw [poissonStoppingDyadicCell_union]
      exact hf
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hm
    exact Or.inr ⟨k, (poissonStoppingDyadic_on_cell T n k ω hk).symm⟩

theorem poissonStoppingDyadic_clipped_countable_range {Ω : Type*}
    (T : Ω → ℝ≥0∞) (n : ℕ) (s : ℝ≥0) :
    (Set.range (fun ω => min (poissonStoppingDyadic T n ω) (s : ℝ≥0∞))).Countable := by
  apply ((poissonStoppingDyadic_countable_range T n).union (Set.countable_singleton (s : ℝ≥0∞))).mono
  rintro _ ⟨ω, rfl⟩
  by_cases h : poissonStoppingDyadic T n ω ≤ (s : ℝ≥0∞)
  · exact Or.inl ⟨ω, (min_eq_left h).symm⟩
  · exact Or.inr (by simp [min_eq_right (le_of_not_ge h)])

end ProSto.Poisson
