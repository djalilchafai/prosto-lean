import ProSto.Gaussian.WickPairingDefinitions
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

/-!
# Ordering and orienting genuine unordered pairings

Source: `ch-gaussiennes.tex:wick`, final combinatorial step. A decoration
orders the blocks and orients every block. Its cardinality is derived from
the actual cardinalities of these finite types.
-/
noncomputable section
namespace ProSto.Gaussian

/-- The exact block cardinality for a pairing of 2n labels. -/
theorem wickPairing_card_parts (n : ℕ) (P : WickPairing (2 * n)) :
    P.val.parts.card = n := by
  have h := wickPairing_twice_card_parts (2 * n) P
  omega

/-- An ordering of all blocks and an orientation of each two-element block. -/
def WickPairingDecoration (n : ℕ) (P : WickPairing (2 * n)) :=
  (Fin n ≃ P.val.parts) × ((b : P.val.parts) → (Fin 2 ≃ b.val))

instance (n : ℕ) (P : WickPairing (2 * n)) : Fintype (WickPairingDecoration n P) := by
  classical
  unfold WickPairingDecoration
  infer_instance

/-- There are exactly n! block orderings and 2^n choices of orientations. -/
theorem wickPairingDecoration_card (n : ℕ) (P : WickPairing (2 * n)) :
    Fintype.card (WickPairingDecoration n P) = n.factorial * 2 ^ n := by
  classical
  have hc : Fintype.card P.val.parts = n := by
    simpa using wickPairing_card_parts n P
  have he : Fin n ≃ P.val.parts := Fintype.equivOfCardEq (by simp [hc])
  have hb (b : P.val.parts) : Fin 2 ≃ b.val :=
    Fintype.equivOfCardEq (by simpa using (P.prop b.val b.prop).symm)
  change Fintype.card ((Fin n ≃ P.val.parts) ×
    ((b : P.val.parts) → (Fin 2 ≃ b.val))) = _
  rw [Fintype.card_prod, Fintype.card_equiv he, Fintype.card_pi]
  simp_rw [Fintype.card_equiv (hb _)]
  simp [wickPairing_card_parts]

/-- Flattening an ordered, oriented pairing labels every endpoint once. -/
def wickPairingDecorationFlatten (n : ℕ) (P : WickPairing (2 * n))
    (D : WickPairingDecoration n P) : (Fin n × Fin 2) ≃ Fin (2 * n) :=
  (Equiv.prodCongr D.1 (Equiv.refl (Fin 2))).trans
    ((Equiv.sigmaEquivProd P.val.parts (Fin 2)).symm.trans
      ((Equiv.sigmaCongrRight D.2).trans
        (P.val.equivSigmaParts.symm.trans (Equiv.subtypeUnivEquiv (by simp)))))

/-- The flattening has precisely the intended endpoint values. -/
theorem wickPairingDecorationFlatten_apply (n : ℕ) (P : WickPairing (2 * n))
    (D : WickPairingDecoration n P) (r : Fin n) (t : Fin 2) :
    wickPairingDecorationFlatten n P D (r, t) = (D.2 (D.1 r) t).val := rfl

end ProSto.Gaussian
