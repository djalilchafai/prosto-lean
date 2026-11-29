import ProSto.Poisson.PoissonStoppingDyadicApproximation

/-! The source upper dyadic approximation decreases to its limiting time,
including the strict following-grid-point convention at dyadic times. -/
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonDyadicUpper_succ_le (n : ℕ) (t : ℝ≥0) :
    poissonDyadicUpper (n+1) t ≤ poissonDyadicUpper n t := by
  have hfloor : Nat.floor (t * (2 : ℝ≥0)^(n+1)) + 1 ≤
      2 * (Nat.floor (t * (2 : ℝ≥0)^n)+1) := by
    apply Nat.succ_le_of_lt
    apply (Nat.floor_lt (by positivity : 0 ≤ t * (2 : ℝ≥0)^(n+1))).mpr
    calc
      t * (2 : ℝ≥0)^(n+1) = (t * 2^n) * 2 := by rw [pow_succ]; ring
      _ < ((Nat.floor (t * (2 : ℝ≥0)^n) : ℝ≥0)+1)*2 :=
        mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) (by norm_num)
      _ = ((2 * (Nat.floor (t * (2 : ℝ≥0)^n)+1) : ℕ) : ℝ≥0) := by push_cast; ring
  have hcast : ((Nat.floor (t * (2 : ℝ≥0)^(n+1))+1 : ℕ) : ℝ≥0) ≤
      2 * ((Nat.floor (t * (2 : ℝ≥0)^n)+1 : ℕ) : ℝ≥0) := by exact_mod_cast hfloor
  unfold poissonDyadicUpper
  apply (div_le_div_iff₀ (by positivity : (0 : ℝ≥0) < 2^(n+1))
    (by positivity : (0 : ℝ≥0) < 2^n)).mpr
  calc
    _ ≤ (2 * ((Nat.floor (t * (2 : ℝ≥0)^n)+1 : ℕ) : ℝ≥0)) * 2^n :=
      mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem poissonDyadicUpper_antitone (t : ℝ≥0) : Antitone (fun n => poissonDyadicUpper n t) :=
  antitone_nat_of_succ_le fun n => poissonDyadicUpper_succ_le n t

theorem poissonStoppingDyadic_antitone {Ω : Type*} (T : Ω → ℝ≥0∞) (ω : Ω) :
    Antitone (fun n => poissonStoppingDyadic T n ω) := by
  intro n k hnk
  by_cases h : T ω = ∞
  · simp [poissonStoppingDyadic, h]
  · simp only [poissonStoppingDyadic, ite_eq_right h]
    exact ENNReal.coe_le_coe.mpr (poissonDyadicUpper_antitone (T ω).toNNReal hnk)

end ProSto.Poisson
