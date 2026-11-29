import ProSto.Gaussian.WickPairingLabelingEquivalence
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! Source `wick`: cardinality of genuine unordered pairings, obtained by the
actual block-order/orientation fiber bijection. -/
noncomputable section
namespace ProSto.Gaussian

/-- The source pairing count, including the unique empty pairing. -/
theorem wickPairing_card (n : ℕ) :
    Fintype.card (WickPairing (2 * n)) = Nat.doubleFactorial (2 * n - 1) := by
  cases n with
  | zero => simp
  | succ n =>
    have hc := wickPairing_ordered_labeling_card (n + 1)
    have hf := Nat.factorial_eq_mul_doubleFactorial (2 * (n + 1) - 1)
    rw [show 2 * (n + 1) - 1 + 1 = 2 * (n + 1) by omega,
      Nat.doubleFactorial_two_mul] at hf
    have hp : 0 < (n + 1).factorial * 2 ^ (n + 1) :=
      Nat.mul_pos (Nat.factorial_pos _) (by positivity)
    nlinarith

end ProSto.Gaussian
