import ProSto.Basics.StableLevyFiniteGridIncrementModel

/-! Every prefix of the actual finite-grid duration sequence fits inside
the terminal grid horizon; no clock bound is assumed of the limit model. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyFiniteGridDuration_total {k : ℕ} (u : Fin (k+1) → ℝ≥0)
    (hu : Monotone u) :
    (∑ j ∈ Finset.range k, stableLevyFiniteGridDuration u j) = u (Fin.last k)-u 0 := by
  have hb := stableLevy_block_gap_sum u hu 0 (Fin.last k) (Fin.zero_le _)
  have hblock : stableLevyBlockIndices (0 : Fin (k+1)) (Fin.last k) = Finset.univ := by
    ext j
    simp [stableLevyBlockIndices,j.isLt]
  rw [hblock] at hb
  rw [Finset.sum_range]
  simpa only [stableLevyFiniteGridDuration_fin] using hb

theorem stableLevyFiniteGridDuration_prefix_exact {k : ℕ} (u : Fin (k+1) → ℝ≥0)
    (hu : Monotone u) (N : ℕ) (hN : N ≤ k) :
    (∑ j ∈ Finset.range N, stableLevyFiniteGridDuration u j) =
      u ⟨N,Nat.lt_succ_iff.mpr hN⟩-u 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hnk : n < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hN
    rw [Finset.sum_range_succ,ih (Nat.le_of_succ_le hN)]
    rw [stableLevyFiniteGridDuration,dite_eq_left hnk]
    apply NNReal.eq
    rw [NNReal.coe_add,
      NNReal.coe_sub (hu (Fin.zero_le _)),
      NNReal.coe_sub (hu (show (⟨n,hnk⟩ : Fin k).castSucc ≤ (⟨n,hnk⟩ : Fin k).succ from Fin.castSucc_le_succ _)),
      NNReal.coe_sub (hu (Fin.zero_le _))]
    simp only [Fin.succ,Fin.castSucc_mk]
    ring

theorem stableLevyFiniteGridDuration_prefix_le {k : ℕ} (u : Fin (k+1) → ℝ≥0)
    (hu : Monotone u) (N : ℕ) :
    (∑ j ∈ Finset.range N, stableLevyFiniteGridDuration u j) ≤ u (Fin.last k) := by
  have hle : (∑ j ∈ Finset.range N, stableLevyFiniteGridDuration u j) ≤
      ∑ j ∈ Finset.range k, stableLevyFiniteGridDuration u j := by
    by_cases hNk : N ≤ k
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNk) (fun _ _ _ => bot_le)
    · have hkN := (not_le.mp hNk).le
      have he : (∑ j ∈ Finset.range k, stableLevyFiniteGridDuration u j) =
          ∑ j ∈ Finset.range N, stableLevyFiniteGridDuration u j := by
        apply Finset.sum_subset (Finset.range_mono hkN)
        intro j hj hjk
        have hj' : ¬j < k := by simpa only [Finset.mem_range] using hjk
        simp only [stableLevyFiniteGridDuration,dite_eq_right hj']
      exact he.ge
  rw [stableLevyFiniteGridDuration_total u hu] at hle
  exact hle.trans tsub_le_self

theorem stableLevyFiniteGridDuration_real_prefix_le {k : ℕ} (u : Fin (k+1) → ℝ≥0)
    (hu : Monotone u) (N : ℕ) :
    (∑ j : Fin N, (stableLevyFiniteGridDuration u j.val : ℝ)) ≤ (u (Fin.last k) : ℝ) := by
  have hh := stableLevyFiniteGridDuration_prefix_le u hu N
  have hr : ((∑ j ∈ Finset.range N, stableLevyFiniteGridDuration u j : ℝ≥0) : ℝ) ≤
      (u (Fin.last k) : ℝ) := by exact_mod_cast hh
  simp only [NNReal.coe_sum] at hr
  rw [Finset.sum_range] at hr
  exact hr

end ProSto.Basics
