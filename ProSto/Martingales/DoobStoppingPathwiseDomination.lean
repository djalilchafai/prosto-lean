import ProSto.Martingales.DoobStoppedProcess

/-!
# Pathwise domination in Doob's integrable-time stopping argument

Source: `ch-martingales.tex`, proof of Doob's stopping theorem, item (ii)(c),
lines 659–670. The text telescopes `M_{n∧T}`, then bounds its absolute value
by `|M₀| + ∑_{k≥1} |M_k-M_{k-1}| 1_{T≥k}`. Since this module represents a
discrete stopping time as a finite-valued map `T : Ω → ℕ`, that infinite
sum has finite support on each outcome; `doobVariationBound` writes the same
quantity as a finite sum through `T`. This module proves the pathwise
telescoping identity and domination only. The expectation estimate using
conditional oscillation bounds and `E(T)` (lines 674–680) is not formalized
here, nor is the ensuing dominated-convergence conclusion.
-/

namespace ProSto.Martingales

/-- The variation bound `D` from the course, with its pointwise finite sum
through the finite-valued stopping time. -/
def doobVariationBound {Ω : Type*} (M : ℕ → Ω → ℝ) (T : Ω → ℕ) (ω : Ω) : ℝ :=
  |M 0 ω| + ∑ k ∈ Finset.Icc 1 (T ω), (|M k ω - M (k - 1) ω|)

private theorem discreteTransform_succ_domination
    {Ω : Type*} (H M : ℕ → Ω → ℝ) (n : ℕ) :
    (fun ω => discreteTransform H M (n + 1) ω) =
      fun ω => discreteTransform H M n ω + H (n + 1) ω * (M (n + 1) ω - M n ω) := by
  funext ω
  change ∑ k ∈ Finset.Icc 1 (n + 1), H k ω * (M k ω - M (k - 1) ω) = _
  rw [Finset.sum_Icc_succ_top (a := 1) (b := n)
    (f := fun k => H k ω * (M k ω - M (k - 1) ω)) (by omega)]
  rw [show n + 1 - 1 = n by omega]
  rfl

/-- With `H_k = 1_{T ≥ k}`, the transform sum stops exactly at `n ∧ T`. -/
private theorem stopping_transform_eq_sum_to_min
    {Ω : Type*} (M : ℕ → Ω → ℝ) (T : Ω → ℕ) :
    ∀ n ω, discreteTransform (doobStoppingIntegrand T) M n ω =
      ∑ k ∈ Finset.Icc 1 (min n (T ω)), (M k ω - M (k - 1) ω) := by
  intro n
  induction n with
  | zero =>
      intro ω
      simp [discreteTransform]
  | succ n ih =>
      intro ω
      rw [congrFun (discreteTransform_succ_domination
        (doobStoppingIntegrand T) M n) ω, ih ω]
      by_cases hT : T ω ≤ n
      · have hmin : min n (T ω) = T ω := Nat.min_eq_right hT
        have hmin' : min (n + 1) (T ω) = T ω := Nat.min_eq_right (by omega)
        rw [hmin, hmin']
        have hzero : doobStoppingIntegrand T (n + 1) ω = 0 := by
          simp [doobStoppingIntegrand]
          omega
        rw [hzero, zero_mul, add_zero]
      · have hmin : min n (T ω) = n := Nat.min_eq_left (by omega)
        have hmin' : min (n + 1) (T ω) = n + 1 := Nat.min_eq_left (by omega)
        have hone : doobStoppingIntegrand T (n + 1) ω = 1 := by
          simp [doobStoppingIntegrand]
          omega
        rw [hmin, hmin', hone, one_mul]
        rw [Finset.sum_Icc_succ_top (a := 1) (b := n)
          (f := fun k => M k ω - M (k - 1) ω) (by omega)]
        rw [show n + 1 - 1 = n by omega]

/-- The stopped value is the initial value plus the course's telescoping sum
over increments through `n ∧ T`. -/
theorem stoppedAt_eq_finite_telescoping_sum
    {Ω : Type*} (M : ℕ → Ω → ℝ) (T : Ω → ℕ) (n : ℕ) (ω : Ω) :
    stoppedAt M T n ω = M 0 ω +
      ∑ k ∈ Finset.Icc 1 (min n (T ω)), (M k ω - M (k - 1) ω) := by
  rw [stoppedAt_eq_initial_add_transform M T n ω,
    stopping_transform_eq_sum_to_min M T n ω]

/-- Pathwise domination by the finite-support version of the variable `D` in
the course. No moment or conditional-increment assumptions are needed for
this pathwise step. -/
theorem stoppedAt_abs_le_doobVariationBound
    {Ω : Type*} (M : ℕ → Ω → ℝ) (T : Ω → ℕ) (n : ℕ) (ω : Ω) :
    |stoppedAt M T n ω| ≤ doobVariationBound M T ω := by
  rw [stoppedAt_eq_finite_telescoping_sum]
  unfold doobVariationBound
  calc
    |M 0 ω + ∑ k ∈ Finset.Icc 1 (min n (T ω)), (M k ω - M (k - 1) ω)|
        ≤ |M 0 ω| + |∑ k ∈ Finset.Icc 1 (min n (T ω)), (M k ω - M (k - 1) ω)| := by
          simpa [Real.norm_eq_abs] using (norm_add_le (M 0 ω)
            (∑ k ∈ Finset.Icc 1 (min n (T ω)), (M k ω - M (k - 1) ω)))
    _ ≤ |M 0 ω| + ∑ k ∈ Finset.Icc 1 (min n (T ω)), (|M k ω - M (k - 1) ω|) := by
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ |M 0 ω| + ∑ k ∈ Finset.Icc 1 (T ω), (|M k ω - M (k - 1) ω|) := by
      apply add_le_add le_rfl
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.min_le_right n (T ω)))
      intro k hk hnot
      exact abs_nonneg _

end ProSto.Martingales
