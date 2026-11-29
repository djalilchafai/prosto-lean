import Mathlib

/-! Actual nonnegative-time dyadic grids, with constant extension after the
terminal point. Zero horizon and zero depth are retained. These deterministic
identities support a genuine refinement construction of quadratic variation. -/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_dyadicGrid (T : ℝ≥0) (n i : ℕ) : ℝ≥0 :=
  min T (T*(i : ℝ≥0)/(2 : ℝ≥0)^n)

lemma continuousLocal_dyadicGrid_mono (T : ℝ≥0) (n : ℕ) :
    Monotone (continuousLocal_dyadicGrid T n) := by
  intro i j hij
  unfold continuousLocal_dyadicGrid
  gcongr

lemma continuousLocal_dyadicGrid_zero (T : ℝ≥0) (n : ℕ) : continuousLocal_dyadicGrid T n 0=0 := by
  simp [continuousLocal_dyadicGrid]

lemma continuousLocal_dyadicGrid_zero_horizon (n i : ℕ) : continuousLocal_dyadicGrid 0 n i=0 := by
  simp [continuousLocal_dyadicGrid]

lemma continuousLocal_dyadicGrid_last (T : ℝ≥0) (n : ℕ) :
    continuousLocal_dyadicGrid T n ((2 : ℕ)^n)=T := by
  simp [continuousLocal_dyadicGrid,mul_div_cancel_right₀,show (2 : ℝ≥0)^n ≠ 0 from pow_ne_zero _ (by norm_num)]

lemma continuousLocal_dyadicGrid_bound (T : ℝ≥0) (n i : ℕ) : continuousLocal_dyadicGrid T n i ≤ T := min_le_left _ _

lemma continuousLocal_dyadicGrid_before_last (T : ℝ≥0) (n i : ℕ) (hi : i ≤ (2 : ℕ)^n) :
    continuousLocal_dyadicGrid T n i=T*(i : ℝ≥0)/(2 : ℝ≥0)^n := by
  apply min_eq_right
  calc
    _ ≤ T*((2 : ℝ≥0)^n)/(2 : ℝ≥0)^n := by gcongr;exact_mod_cast hi
    _ = T := mul_div_cancel_right₀ _ (pow_ne_zero _ (by norm_num))

lemma continuousLocal_dyadicGrid_after_last (T : ℝ≥0) (n i : ℕ) (hi : (2 : ℕ)^n ≤ i) :
    continuousLocal_dyadicGrid T n i=T := by
  apply le_antisymm (continuousLocal_dyadicGrid_bound T n i)
  calc
    T=continuousLocal_dyadicGrid T n ((2 : ℕ)^n) := (continuousLocal_dyadicGrid_last T n).symm
    _ ≤ _ := continuousLocal_dyadicGrid_mono T n hi

lemma continuousLocal_dyadicGrid_refine (T : ℝ≥0) (n m i : ℕ) :
    continuousLocal_dyadicGrid T (n+m) (i*(2 : ℕ)^m)=continuousLocal_dyadicGrid T n i := by
  unfold continuousLocal_dyadicGrid
  congr 1
  push_cast
  rw [pow_add]
  field_simp

end
end ProSto.Martingales
