import Mathlib.Order.Partition.Finpartition
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The actual unordered pairings in the source Wick formula

Source: `ch-gaussiennes.tex:wick`. A pairing is a partition of all labels
into two-element blocks; it is not an ordered list or a recursive count.
-/
open MeasureTheory
noncomputable section
namespace ProSto.Gaussian

/-- Genuine sets of unordered disjoint pairs covering every label once. -/
def WickPairing (m : ℕ) :=
  {P : Finpartition (Finset.univ : Finset (Fin m)) //
    ∀ b ∈ P.parts, b.card = 2}

instance (m : ℕ) : Fintype (WickPairing m) := by
  classical
  unfold WickPairing
  infer_instance

/-- Each genuine pairing has exactly half as many blocks as labels. -/
theorem wickPairing_twice_card_parts (m : ℕ) (P : WickPairing m) :
    2 * P.val.parts.card = m := by
  classical
  calc
    2 * P.val.parts.card = ∑ _b ∈ P.val.parts, (2 : ℕ) := by simp [mul_comm]
    _ = ∑ b ∈ P.val.parts, b.card := Finset.sum_congr rfl (fun b hb => (P.prop b hb).symm)
    _ = m := by simpa using P.val.sum_card_parts

/-- The block weight uses its two endpoints, with no arbitrary orientation. -/
def wickPairingWeight {m : ℕ} (P : WickPairing m) (C : Fin m → Fin m → ℝ) : ℝ :=
  ∏ b ∈ P.val.parts,
    if hb : b.Nonempty then C (b.min' hb) (b.max' hb) else 0

/-- There is exactly one pairing of the empty set, with no blocks. -/
instance : Unique (WickPairing 0) where
  default := ⟨Finpartition.empty _, by simp⟩
  uniq P := by
    apply Subtype.ext
    apply Finpartition.ext
    have hcard : P.val.parts.card = 0 := by
      have h := wickPairing_twice_card_parts 0 P
      omega
    exact Finset.card_eq_zero.mp hcard

/-- Empty products give the correct zero-order pairing weight. -/
theorem wickPairing_zero_weight (C : Fin 0 → Fin 0 → ℝ) (P : WickPairing 0) :
    wickPairingWeight P C = 1 := by
  classical
  have h : P = default := Subsingleton.elim _ _
  subst P
  simp [wickPairingWeight, default]

end ProSto.Gaussian
