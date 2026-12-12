import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Deterministic finite-prefix algebra for the active `tlcm-trunc`,
ch-martingales.tex:2951–3003. These are intermediate pathwise facts, not
probabilistic assumptions or a substitute for either source endpoint. -/
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales

def martingaleCltPrefix (v : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, v k

def martingaleCltLocalized (v x : ℕ → ℝ) (C : ℝ) (k : ℕ) : ℝ :=
  if martingaleCltPrefix v (k+1) ≤ C then x k else 0

theorem martingaleCltPrefix_monotone (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k) :
    Monotone (martingaleCltPrefix v) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [martingaleCltPrefix, Finset.sum_range_succ]
  exact le_add_of_nonneg_right (hv n)

theorem martingaleCltLocalized_variance_nonneg (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k)
    (C : ℝ) (k : ℕ) : 0 ≤ martingaleCltLocalized v v C k := by
  unfold martingaleCltLocalized
  split_ifs
  · exact hv k
  · exact le_rfl

theorem martingaleCltLocalized_variance_le (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k)
    (C : ℝ) (k : ℕ) : martingaleCltLocalized v v C k ≤ v k := by
  unfold martingaleCltLocalized
  split_ifs <;> simp_all

theorem martingaleCltLocalized_prefix_le_original (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k)
    (C : ℝ) (n : ℕ) :
    martingaleCltPrefix (martingaleCltLocalized v v C) n ≤ martingaleCltPrefix v n :=
  Finset.sum_le_sum fun k _ => martingaleCltLocalized_variance_le v hv C k

/-- The gate uses the current cumulative variance, so even the crossing
increment is removed. This is the source localization's exact <=C bound. -/
theorem martingaleCltLocalized_prefix_le (v : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k)
    (C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    martingaleCltPrefix (martingaleCltLocalized v v C) n ≤ C := by
  induction n with
  | zero => simpa [martingaleCltPrefix] using hC
  | succ n ih =>
    by_cases hn : martingaleCltPrefix v (n+1) ≤ C
    · exact (martingaleCltLocalized_prefix_le_original v hv C (n+1)).trans hn
    · change (∑ k ∈ Finset.range (n+1), martingaleCltLocalized v v C k) ≤ C
      rw [Finset.sum_range_succ]
      change martingaleCltPrefix (martingaleCltLocalized v v C) n +
        martingaleCltLocalized v v C n ≤ C
      rw [martingaleCltLocalized, ite_eq_right hn, add_zero]
      exact ih

/-- Every original summand agrees on the actual event of no variance overflow. -/
theorem martingaleCltLocalized_eq_on_no_overflow (v x : ℕ → ℝ) (hv : ∀ k, 0 ≤ v k)
    (C : ℝ) (n : ℕ) (hV : martingaleCltPrefix v n ≤ C) (k : ℕ) (hk : k < n) :
    martingaleCltLocalized v x C k = x k := by
  have h := (martingaleCltPrefix_monotone v hv (show k+1 ≤ n by omega)).trans hV
  simp [martingaleCltLocalized, h]

theorem martingaleCltLocalized_sum_eq_on_no_overflow (v x : ℕ → ℝ)
    (hv : ∀ k, 0 ≤ v k) (C : ℝ) (n : ℕ) (hV : martingaleCltPrefix v n ≤ C) :
    martingaleCltPrefix (martingaleCltLocalized v x C) n = martingaleCltPrefix x n := by
  apply Finset.sum_congr rfl
  intro k hk
  exact martingaleCltLocalized_eq_on_no_overflow v x hv C n hV k (Finset.mem_range.mp hk)

/-- Source `tlcm-trunc` (b), pathwise bound before integration: the actual
conditional-tail estimate will supply v_k <= delta² + tail_k. -/
theorem martingaleClt_variance_squares_le (v tail : ℕ → ℝ) (n : ℕ) (δ : ℝ)
    (hv : ∀ k, 0 ≤ v k) (htail : ∀ k, 0 ≤ tail k)
    (hsmall : ∀ k, k < n → v k ≤ δ^2 + tail k) :
    (∑ k ∈ Finset.range n, (v k)^2) ≤
      (δ^2 + martingaleCltPrefix tail n) * martingaleCltPrefix v n := by
  have hbound (k : ℕ) (hk : k ∈ Finset.range n) :
      v k ≤ δ^2 + martingaleCltPrefix tail n := by
    exact (hsmall k (Finset.mem_range.mp hk)).trans
      (add_le_add le_rfl (Finset.single_le_sum (fun j _ => htail j) hk))
  calc
    _ ≤ ∑ k ∈ Finset.range n, (δ^2 + martingaleCltPrefix tail n) * v k := by
      apply Finset.sum_le_sum
      intro k hk
      simpa only [pow_two] using mul_le_mul_of_nonneg_right (hbound k hk) (hv k)
    _ = _ := by simp [martingaleCltPrefix, Finset.mul_sum]

end ProSto.Martingales
