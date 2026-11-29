import ProSto.Brownian.MBSLLNBrownianGridDoobSource

/-!
# Finite dyadic grid times for the Brownian block

Source: `ch-brownien.tex`, proof of `MBSLLN`, lines 868–870. This defines the
finite dyadic grid times and proves their pointwise bounds. The inclusion of
grids between levels, density/exhaustion, and monotonicity of grid maxima are
separate steps and are not asserted here.
-/

open MeasureTheory
open scoped NNReal

namespace ProSto.Brownian

noncomputable section

/-- The level-`m` time grid on `[0,2^(n+1)]`, continued constantly after its
last grid point so it is a monotone sequence indexed by all naturals. -/
def dyadicBlockGridTime (n m k : ℕ) : ℝ≥0 :=
  min ((2 : ℝ≥0) ^ (n + 1))
    ((k : ℝ≥0) * (2 : ℝ≥0) ^ (n + 1) / (2 : ℝ≥0) ^ m)

theorem monotone_dyadicBlockGridTime (n m : ℕ) :
    Monotone (dyadicBlockGridTime n m) := by
  intro i j hij
  dsimp [dyadicBlockGridTime]
  apply min_le_min
  · exact le_rfl
  · gcongr

theorem dyadicBlockGridTime_zero (n m : ℕ) : dyadicBlockGridTime n m 0 = 0 := by
  simp [dyadicBlockGridTime]

theorem dyadicBlockGridTime_terminal (n m : ℕ) :
    dyadicBlockGridTime n m (2 ^ m) = (2 : ℝ≥0) ^ (n + 1) := by
  simp [dyadicBlockGridTime]

theorem dyadicBlockGridTime_le_terminal (n m k : ℕ) :
    dyadicBlockGridTime n m k ≤ (2 : ℝ≥0) ^ (n + 1) :=
  min_le_left _ _

theorem dyadicBlockGridTime_lower_on_block (n m j : ℕ)
    (hjlo : 2 ^ (m - 1) ≤ j) (hm : 0 < m) :
    (2 : ℝ≥0) ^ n ≤ dyadicBlockGridTime n m j := by
  dsimp [dyadicBlockGridTime]
  apply le_min
  · exact pow_le_pow_right₀ (by norm_num) (by omega)
  · have hjlo' : (2 : ℝ≥0) ^ (m - 1) ≤ (j : ℝ≥0) := by exact_mod_cast hjlo
    have hN : (2 : ℝ≥0) ^ m = 2 * (2 : ℝ≥0) ^ (m - 1) := by
      rw [show m = (m - 1) + 1 by omega, pow_succ]
      norm_num [mul_comm]
    have hden : 0 < (2 : ℝ≥0) ^ m := pow_pos (by norm_num) _
    have hbhalf : (2 : ℝ≥0) ^ (n + 1) / 2 = (2 : ℝ≥0) ^ n := by
      rw [pow_succ]
      field_simp
    rw [← hbhalf, le_div_iff₀ hden]
    have hscale : (2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ m =
        (2 : ℝ≥0) ^ (n + 1) * (2 : ℝ≥0) ^ (m - 1) := by
      rw [hN, pow_succ]
      ring
    have hmul := mul_le_mul_of_nonneg_left hjlo' (by positivity :
      (0 : ℝ≥0) ≤ (2 : ℝ≥0) ^ (n + 1))
    calc
      ((2 : ℝ≥0) ^ (n + 1) / 2) * (2 : ℝ≥0) ^ m =
          (2 : ℝ≥0) ^ n * (2 : ℝ≥0) ^ m := by rw [hbhalf]
      _ =
          (2 : ℝ≥0) ^ (n + 1) * (2 : ℝ≥0) ^ (m - 1) := hscale
      _ ≤ (j : ℝ≥0) * (2 : ℝ≥0) ^ (n + 1) := by simpa [mul_comm] using hmul

end

end ProSto.Brownian
