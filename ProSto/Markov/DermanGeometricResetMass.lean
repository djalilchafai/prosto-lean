import ProSto.Markov.FiniteAndIidPositiveRecurrence

/-!
# Explicit source Derman probabilities with positive product

Source: `ch-markov.tex:mesloisinv`, Derman example 1689–1705. The source
requires `0<p_x<1` and a strictly positive product. Here, at state n+1,
choose `p_(n+1)=1-2^(-(n+2))`. The reset probabilities sum to 1/2.
The elementary finite-product union bound gives every upward product at
least 1/2, hence its actual infinite product is positive.
-/
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- Reset probability at source state n+1. -/
def dermanResetMass (n : ℕ) : NNReal := (1 / 2 : NNReal) ^ (n + 2)

/-- Upward probability at source state n+1. -/
def dermanUpMass (n : ℕ) : NNReal := 1 - dermanResetMass n

theorem dermanResetMass_pos_lt_one (n : ℕ) : 0 < dermanResetMass n ∧ dermanResetMass n < 1 := by
  refine ⟨pow_pos (by norm_num) _, ?_⟩
  exact pow_lt_one₀ (by positivity) (by norm_num) (by omega)

theorem dermanUpMass_pos_lt_one (n : ℕ) : 0 < dermanUpMass n ∧ dermanUpMass n < 1 := by
  unfold dermanUpMass
  exact ⟨tsub_pos_iff_lt.mpr (dermanResetMass_pos_lt_one n).2,
    tsub_lt_self (by norm_num) (dermanResetMass_pos_lt_one n).1⟩

/-- The explicit reset sequence has total probability 1/2. -/
theorem tsum_dermanResetMass :
    (∑' n : ℕ, (dermanResetMass n : ℝ≥0∞)) = ((1 / 2 : NNReal) : ℝ≥0∞) := by
  unfold dermanResetMass
  simp_rw [ENNReal.coe_pow, pow_add]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  norm_cast
  norm_num
  have h := congrArg (fun z : NNReal => (z : ℝ≥0∞))
    (by norm_num : (2 : NNReal) * 4⁻¹ = 2⁻¹)
  simpa [ENNReal.coe_mul, ENNReal.coe_inv] using h

private theorem finite_product_union_bound (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n ∧ q n ≤ 1)
    (s : Finset ℕ) : 1 - ∑ n ∈ s, q n ≤ ∏ n ∈ s, (1 - q n) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hsum : 0 ≤ ∑ n ∈ s, q n := Finset.sum_nonneg (fun n _ => (hq n).1)
    have hmul := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hq a).2)
    nlinarith [mul_nonneg (hq a).1 hsum]

/-- Every finite upward product satisfies the explicit source lower bound. -/
theorem dermanUpMass_finprod_lower (s : Finset ℕ) :
    ((1 / 2 : NNReal) : ℝ≥0∞) ≤ ∏ n ∈ s, (dermanUpMass n : ℝ≥0∞) := by
  have hsum : (∑ n ∈ s, (dermanResetMass n : ℝ≥0∞)) ≤ ((1 / 2 : NNReal) : ℝ≥0∞) := by
    rw [← tsum_dermanResetMass]
    exact ENNReal.sum_le_tsum s
  have hsumReal : (∑ n ∈ s, (dermanResetMass n : ℝ)) ≤ (1 / 2 : ℝ) := by
    exact_mod_cast hsum
  have hunion := finite_product_union_bound (fun n => (dermanResetMass n : ℝ))
    (fun n => ⟨(dermanResetMass n).coe_nonneg,
      by exact_mod_cast (dermanResetMass_pos_lt_one n).2.le⟩) s
  have hprodReal : (1 / 2 : ℝ) ≤ ∏ n ∈ s, (dermanUpMass n : ℝ) := by
    have hp (n : ℕ) : (dermanUpMass n : ℝ) = 1 - (dermanResetMass n : ℝ) :=
      NNReal.coe_sub (dermanResetMass_pos_lt_one n).2.le
    simp_rw [hp]
    linarith
  exact_mod_cast hprodReal

/-- The source positive infinite-product condition is verified for these
concrete probabilities, rather than assumed. -/
theorem dermanUpMass_tprod_positive :
    0 < ∏' n : ℕ, (dermanUpMass n : ℝ≥0∞) := by
  have hle : ∀ n, (dermanUpMass n : ℝ≥0∞) ≤ 1 := by
    intro n
    exact_mod_cast (dermanUpMass_pos_lt_one n).2.le
  rw [ENNReal.tprod_eq_iInf_prod hle]
  have hlower : ((1 / 2 : NNReal) : ℝ≥0∞) ≤
      ⨅ s : Finset ℕ, ∏ n ∈ s, (dermanUpMass n : ℝ≥0∞) :=
    le_iInf dermanUpMass_finprod_lower
  exact lt_of_lt_of_le (by norm_num) hlower

end ProSto.Markov
