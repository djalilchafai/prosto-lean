import ProSto.Markov.InvariantWeightAlgebra

/-!
# Finite-horizon occupation minimality under return killing

Source: `ch-markov.tex:inv-irr`, lines 1858–1867. The invariant equation,
normalized to value one at `x`, is iterated with the state `x` removed from
positive times. This purely algebraic stage is later instantiated with the
actual surviving probabilities, whose recursion is proved from the chain.
-/
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [DecidableEq E]

/-- Finite-horizon killed occupation is bounded by any normalized invariant
weight, by iterating the invariant equation as in the course. -/
theorem killedOccupation_prefix_le_invariant
    (K : E → E → ℝ≥0∞) (x : E) (q : ℕ → E → ℝ≥0∞)
    (hqzero : ∀ y, q 0 y = if y = x then 1 else 0)
    (hqsucc : ∀ n y, q (n + 1) y = if y = x then 0 else ∑' z, K z y * q n z)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (hx : μ x = 1)
    (n : ℕ) (y : E) :
    (∑ k : Fin n, q k.val y) ≤ μ y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero]
    by_cases hy : y = x
    · subst y
      simp [hqzero, hqsucc, hx]
    · rw [hqzero y, ite_eq_right hy, zero_add]
      have hsum : (∑ k : Fin n, q k.succ.val y) =
          ∑' z, K z y * (∑ k : Fin n, q k.val z) := by
        simp_rw [Fin.val_succ, hqsucc, ite_eq_right hy]
        calc
          (∑ k : Fin n, ∑' z, K z y * q k.val z) =
              ∑' k : Fin n, ∑' z, K z y * q k.val z := (tsum_fintype _).symm
          _ = ∑' z, ∑' k : Fin n, K z y * q k.val z := ENNReal.tsum_comm
          _ = ∑' z, K z y * (∑ k : Fin n, q k.val z) := by
            apply tsum_congr
            intro z
            rw [ENNReal.tsum_mul_left, tsum_fintype]
      rw [hsum]
      calc
        (∑' z, K z y * ∑ k : Fin n, q k.val z) ≤ ∑' z, K z y * μ z := by
          apply ENNReal.tsum_le_tsum
          intro z
          exact mul_le_mul_right (ih z) _
        _ = μ y := hμ y

/-- Monotone limit of the finite-horizon bounds gives the complete occupation
bound. This is the `n→∞` step in the course proof. -/
theorem killedOccupation_tsum_le_invariant
    (K : E → E → ℝ≥0∞) (x : E) (q : ℕ → E → ℝ≥0∞)
    (hqzero : ∀ y, q 0 y = if y = x then 1 else 0)
    (hqsucc : ∀ n y, q (n + 1) y = if y = x then 0 else ∑' z, K z y * q n z)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (hx : μ x = 1) (y : E) :
    (∑' n, q n y) ≤ μ y := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro n
  rw [Finset.sum_range]
  exact killedOccupation_prefix_le_invariant K x q hqzero hqsucc μ hμ hx n y

end ProSto.Markov
