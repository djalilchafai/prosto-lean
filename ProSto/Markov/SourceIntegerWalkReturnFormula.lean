import ProSto.Markov.SourceIntegerWalkToeplitz
import ProSto.Markov.KernelIteratesAndPaths
import Mathlib.Data.Nat.Choose.Cast

/-! The odd and even return formulas for the simple symmetric integer walk,
`ch-markov.tex` line 983. -/

open scoped ENNReal
namespace ProSto.Markov

/-- The matrix atoms of the source integer walk at parameter one half. -/
noncomputable def symmetricIntegerWalkKernel (x y : ℤ) : ℝ≥0∞ :=
  integerWalkStepKernel (2 : ℝ≥0∞)⁻¹ x {y}

private theorem return_power_step (n : ℕ) (y : ℤ) :
    countableKernelPower symmetricIntegerWalkKernel (n + 1) 0 y =
      (countableKernelPower symmetricIntegerWalkKernel n 0 (y - 1) +
       countableKernelPower symmetricIntegerWalkKernel n 0 (y + 1)) * (2 : ℝ≥0∞)⁻¹ := by
  have entries (z : ℤ) : symmetricIntegerWalkKernel z y =
      (if z = y-1 then (2 : ℝ≥0∞)⁻¹ else 0) + (if z = y+1 then (2 : ℝ≥0∞)⁻¹ else 0) := by
    rw [symmetricIntegerWalkKernel, integerWalkStepKernel_diagonals, ENNReal.one_sub_inv_two]
    split_ifs <;> first | omega | simp_all
  change (∑' z, countableKernelPower symmetricIntegerWalkKernel n 0 z * symmetricIntegerWalkKernel z y) = _
  simp_rw [entries, mul_add, mul_ite, mul_zero]
  rw [ENNReal.tsum_add]
  simp [add_mul]

/-- A reachable endpoint after n steps is of the form 2j−n, where j counts right steps. -/
private theorem return_power_zero_of_unattainable (n : ℕ) (y : ℤ)
    (h : ¬ ∃ j : ℕ, y = 2 * (j : ℤ) - n) :
    countableKernelPower symmetricIntegerWalkKernel n 0 y = 0 := by
  induction n generalizing y with
  | zero =>
    have hy : (0 : ℤ) ≠ y := by
      rintro rfl
      exact h ⟨0, by norm_num⟩
    simp [countableKernelPower, hy]
  | succ n ih =>
    rw [return_power_step, ih (y-1) (by rintro ⟨j, hj⟩; exact h ⟨j+1, by omega⟩),
      ih (y+1) (by rintro ⟨j, hj⟩; exact h ⟨j, by omega⟩)]
    simp

private theorem return_power_binomial (n j : ℕ) :
    countableKernelPower symmetricIntegerWalkKernel n 0 (2 * (j : ℤ) - n) =
      (n.choose j : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => simp [countableKernelPower]
    | succ j =>
      simp [countableKernelPower]
      omega
  | succ n ih =>
    rw [return_power_step]
    cases j with
    | zero =>
      rw [return_power_zero_of_unattainable n _ (by rintro ⟨j, hj⟩; omega)]
      rw [show (2 * ((0 : ℕ) : ℤ) - ↑(n+1) + 1) = 2 * ((0 : ℕ) : ℤ) - n by omega, ih 0]
      simp [pow_succ]
    | succ j =>
      rw [show 2 * ((j+1 : ℕ) : ℤ) - ↑(n+1) - 1 = 2 * (j : ℤ) - n by omega,
        show 2 * ((j+1 : ℕ) : ℤ) - ↑(n+1) + 1 = 2 * ((j+1 : ℕ) : ℤ) - n by omega,
        ih, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

/-- The source atom at the origin vanishes after an odd number of steps and
has the printed factorial value after 2k steps, including k=0. -/
theorem symmetric_integer_walk_return_formula (k : ℕ) :
    countableKernelPower symmetricIntegerWalkKernel (2*k+1) 0 0 = 0 ∧
    countableKernelPower symmetricIntegerWalkKernel (2*k) 0 0 =
      (2 : ℝ≥0∞)⁻¹ ^ (2*k) * (((2*k).factorial : ℝ≥0∞) / (k.factorial : ℝ≥0∞)^2) := by
  constructor
  · exact return_power_zero_of_unattainable _ _ (by rintro ⟨j, hj⟩; omega)
  · have choose : ((2*k).choose k : NNReal) =
        ((2*k).factorial : NNReal) / (k.factorial : NNReal)^2 := by
      rw [Nat.cast_choose NNReal (show k ≤ 2*k by omega), show 2*k-k = k by omega, pow_two]
    have h := return_power_binomial (2*k) k
    rw [show 2*(k : ℤ) - ↑(2*k) = 0 by omega] at h
    rw [h, mul_comm]
    congr 1
    have hc := congrArg (fun t : NNReal => (t : ℝ≥0∞)) choose
    simpa [ENNReal.coe_div, Nat.factorial_ne_zero] using hc

end ProSto.Markov
