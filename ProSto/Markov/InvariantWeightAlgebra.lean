import ProSto.Markov.MeanVisitsBeforeReturnComplete

/-!
# Algebra of invariant weights in the source measure convention

Source: `ch-markov.tex:inv-irr`, lines 1853–1879, and the chapter convention
at lines 63–74. Source measures have finite singleton masses and are nonzero.
This module proves the power, charging, normalization and residual steps used
in the source proof. Occupation domination is not assumed at an endpoint.
-/
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*}

/-- The singleton equation for an invariant measure, using the same
orientation as the occupation kernel-flow identity. -/
def InvariantENNWeight (K : E → E → ℝ≥0∞) (μ : E → ℝ≥0∞) : Prop :=
  ∀ y, (∑' z, K z y * μ z) = μ y

/-- Invariance is preserved by every right kernel power. -/
theorem invariantENNWeight_kernelPower [DecidableEq E]
    (K : E → E → ℝ≥0∞) (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ)
    (n : ℕ) (y : E) :
    (∑' z, countableKernelPower K n z y * μ z) = μ y := by
  induction n generalizing y with
  | zero => simp [countableKernelPower]
  | succ n ih =>
    change (∑' z, (∑' w, countableKernelPower K n z w * K w y) * μ z) = μ y
    simp_rw [← ENNReal.tsum_mul_right]
    rw [ENNReal.tsum_comm]
    calc
      (∑' w, ∑' z, countableKernelPower K n z w * K w y * μ z) =
          ∑' w, K w y * ∑' z, countableKernelPower K n z w * μ z := by
        apply tsum_congr
        intro w
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro z
        ac_rfl
      _ = ∑' w, K w y * μ w := by simp_rw [ih]
      _ = μ y := hμ y

/-- The first step of `inv-irr`: irreducibility propagates any nonzero
invariant mass to every state. -/
theorem invariantENNWeight_pos_of_irreducible [DecidableEq E]
    (K : E → E → ℝ≥0∞) (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ)
    (hnonzero : ∃ z, 0 < μ z)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (y : E) : 0 < μ y := by
  obtain ⟨z, hz⟩ := hnonzero
  obtain ⟨n, _, hzy⟩ := hirr z y
  have hbound := subinvariantWeight_mul_kernelPower_le K μ (fun v => (hμ v).le) n z y
  exact lt_of_lt_of_le (ENNReal.mul_pos (ne_of_gt hz) (ne_of_gt hzy)) hbound

/-- Normalization at one state preserves invariance, with finite value one
at that state when its mass is positive and finite. -/
theorem invariantENNWeight_normalize
    (K : E → E → ℝ≥0∞) (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (x : E)
    (hpos : μ x ≠ 0) (hfinite : μ x ≠ ⊤) :
    InvariantENNWeight K (fun y => μ y / μ x) ∧ μ x / μ x = 1 := by
  constructor
  · intro y
    simp only [div_eq_mul_inv]
    calc
      (∑' z, K z y * (μ z * (μ x)⁻¹)) =
          (∑' z, K z y * μ z) * (μ x)⁻¹ := by
        simp_rw [← mul_assoc]
        exact ENNReal.tsum_mul_right
      _ = μ y * (μ x)⁻¹ := by rw [hμ y]
  · exact ENNReal.div_self hpos hfinite

/-- The invariant residual step in the source proof. Finiteness is used
precisely to cancel the common summand, avoiding `∞-∞`. -/
theorem invariantENNWeight_residual
    (K : E → E → ℝ≥0∞) (μ ν : E → ℝ≥0∞)
    (hμ : InvariantENNWeight K μ) (hν : InvariantENNWeight K ν)
    (hdom : ∀ y, ν y ≤ μ y) (hfinite : ∀ y, ν y ≠ ⊤) :
    InvariantENNWeight K (fun y => μ y - ν y) := by
  intro y
  apply (ENNReal.add_right_inj (hfinite y)).mp
  change ν y + (∑' z, K z y * (μ z - ν z)) = ν y + (μ y - ν y)
  calc
    ν y + (∑' z, K z y * (μ z - ν z)) =
        (∑' z, K z y * ν z) + (∑' z, K z y * (μ z - ν z)) := by rw [hν y]
    _ = (∑' z, (K z y * ν z + K z y * (μ z - ν z))) := ENNReal.tsum_add.symm
    _ =
        ∑' z, K z y * μ z := by
      apply tsum_congr
      intro z
      rw [← mul_add, add_tsub_cancel_of_le (hdom z)]
    _ = μ y := hμ y
    _ = ν y + (μ y - ν y) := (add_tsub_cancel_of_le (hdom y)).symm

/-- A subinvariant nonnegative residual which vanishes at `x` vanishes
everywhere, by a positive power from each state back to `x`. -/
theorem subinvariantENNWeight_eq_zero_of_zero_at_irreducible [DecidableEq E]
    (K : E → E → ℝ≥0∞) (ρ : E → ℝ≥0∞)
    (hsub : ∀ y, (∑' z, K z y * ρ z) ≤ ρ y) (x : E) (hx : ρ x = 0)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v) :
    ∀ y, ρ y = 0 := by
  intro y
  obtain ⟨n, _, hpos⟩ := hirr y x
  have hbound := subinvariantWeight_mul_kernelPower_le K ρ hsub n y x
  rw [hx] at hbound
  have hmul : ρ y * countableKernelPower K n y x = 0 := le_antisymm hbound bot_le
  exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hpos)

end ProSto.Markov
