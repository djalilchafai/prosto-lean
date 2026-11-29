import Mathlib

/-! Explicit countable probability budgets for all compact bounds and all
compact-horizon moduli in the construction of a common compact path set. -/
open Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def donskerBoundBudget (ε : ℝ) (R : ℕ) : ℝ := ε*(1/2 : ℝ)^(R+2)
def donskerModulusBudget (ε : ℝ) (R j : ℕ) : ℝ := ε*(1/2 : ℝ)^(R+j+3)

theorem donskerBoundBudget_pos (ε : ℝ) (hε : 0 < ε) (R : ℕ) : 0 < donskerBoundBudget ε R := by
  unfold donskerBoundBudget
  positivity

theorem donskerModulusBudget_pos (ε : ℝ) (hε : 0 < ε) (R j : ℕ) : 0 < donskerModulusBudget ε R j := by
  unfold donskerModulusBudget
  positivity

theorem donsker_tightness_budgets_sum (ε : ℝ) (hε : 0 ≤ ε) :
    (∑' R : ℕ, ENNReal.ofReal (donskerBoundBudget ε R)) +
      (∑' R : ℕ, ∑' j : ℕ, ENNReal.ofReal (donskerModulusBudget ε R j)) = ENNReal.ofReal ε := by
  have hhalf : ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ)<2)]
    norm_num
  have hb (R : ℕ) : ENNReal.ofReal (donskerBoundBudget ε R) =
      ENNReal.ofReal ε*(1/2 : ℝ≥0∞)^(R+2) := by
    unfold donskerBoundBudget
    rw [ENNReal.ofReal_mul hε, ENNReal.ofReal_pow (by norm_num : (0 : ℝ)≤1/2), hhalf]
  have hm (R j : ℕ) : ENNReal.ofReal (donskerModulusBudget ε R j) =
      ENNReal.ofReal ε*(1/2 : ℝ≥0∞)^(R+j+3) := by
    unfold donskerModulusBudget
    rw [ENNReal.ofReal_mul hε, ENNReal.ofReal_pow (by norm_num : (0 : ℝ)≤1/2), hhalf]
  simp only [hb, hm, pow_add]
  simp_rw [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  simp_rw [ENNReal.tsum_geometric]
  norm_num
  rw [← mul_add]
  have he2 : (2 : ℝ≥0∞)*2⁻¹^2 = 2⁻¹ := by
    calc
      _ = ((2 : ℝ≥0∞)*2⁻¹)*2⁻¹ := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have he3 : (2 : ℝ≥0∞)*(2*2⁻¹^3) = 2⁻¹ := by
    calc
      _ = ((2 : ℝ≥0∞)*2⁻¹)*(2*2⁻¹)*2⁻¹ := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]; simp
  rw [he2, he3, ENNReal.inv_two_add_inv_two, mul_one]

end ProSto.Brownian
