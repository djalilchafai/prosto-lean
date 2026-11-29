import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.NNReal.Basic

/-! The strict dyadic upper approximation printed in `strong:markov:pp`:
even grid points are sent to the following grid point. -/
open Filter Set
open scoped NNReal Topology
noncomputable section
namespace ProSto.Poisson

def poissonDyadicUpper (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((Nat.floor (t * 2^n) + 1 : ℕ) : ℝ≥0) / 2^n

theorem poissonDyadicUpper_gt (n : ℕ) (t : ℝ≥0) : t < poissonDyadicUpper n t := by
  unfold poissonDyadicUpper
  apply (lt_div_iff₀ (by positivity : (0 : ℝ≥0) < 2^n)).mpr
  simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t * 2^n)

theorem poissonDyadicUpper_le (n : ℕ) (t : ℝ≥0) :
    poissonDyadicUpper n t ≤ t + (1/2 : ℝ≥0)^n := by
  unfold poissonDyadicUpper
  rw [div_pow, one_pow]
  apply (div_le_iff₀ (by positivity : (0 : ℝ≥0) < 2^n)).mpr
  rw [add_mul, div_mul_cancel₀ _ (by positivity : (2 : ℝ≥0)^n ≠ 0)]
  simpa only [Nat.cast_add, Nat.cast_one, add_comm] using add_le_add_right (Nat.floor_le (by positivity : 0 ≤ t * 2^n)) 1

theorem poissonDyadicUpper_tendsto (t : ℝ≥0) :
    Tendsto (fun n => poissonDyadicUpper n t) atTop (𝓝 t) := by
  have hlim : Tendsto (fun n : ℕ => t + (1/2 : ℝ≥0)^n) atTop (𝓝 t) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ≥0) ≤ 1/2)
      (by norm_num : (1/2 : ℝ≥0) < 1)).const_add t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (poissonDyadicUpper_gt n t).le) (fun n => poissonDyadicUpper_le n t)

theorem poissonDyadicUpper_cell (n k : ℕ) (t : ℝ≥0) :
    Nat.floor (t * (2 : ℝ≥0)^n) = k ↔
      (k : ℝ≥0) / 2^n ≤ t ∧ t < ((k+1 : ℕ) : ℝ≥0) / 2^n := by
  rw [Nat.floor_eq_iff (by positivity : 0 ≤ t * (2 : ℝ≥0)^n), div_le_iff₀ (by positivity : (0 : ℝ≥0) < 2^n),
    lt_div_iff₀ (by positivity : (0 : ℝ≥0) < 2^n), Nat.cast_add, Nat.cast_one]

theorem poissonDyadicUpper_zero (n : ℕ) : poissonDyadicUpper n 0 = (1/2 : ℝ≥0)^n := by
  simp [poissonDyadicUpper]

end ProSto.Poisson
