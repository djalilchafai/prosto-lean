import ProSto.Gaussian.WickPairingOfLabeling

/-!
# The actual fiber bijection for unordered pairings

Source: `ch-gaussiennes.tex:wick`, ordering the pairs and orienting their
endpoints. Every labeling has a unique underlying pairing and decoration.
-/
noncomputable section
namespace ProSto.Gaussian
open Finset

/-- A flattened row is precisely its genuine unordered block. -/
theorem wickPairingDecoration_row (n : ℕ) (P : WickPairing (2 * n))
    (D : WickPairingDecoration n P) (r : Fin n) :
    wickLabelingRow n (wickPairingDecorationFlatten n P D) r = (D.1 r).val := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨t, _, ht⟩ := mem_image.mp ha
    rw [wickPairingDecorationFlatten_apply] at ht
    exact ht ▸ (D.2 (D.1 r) t).prop
  · intro ha
    obtain ⟨t, ht⟩ := (D.2 (D.1 r)).surjective ⟨a, ha⟩
    exact mem_image.mpr ⟨t, mem_univ _, congrArg Subtype.val ht⟩

/-- Recovering the pairing from a flattened decoration gives the same pairing. -/
theorem wickPairingOfDecorationFlatten (n : ℕ) (P : WickPairing (2 * n))
    (D : WickPairingDecoration n P) :
    wickPairingOfLabeling n (wickPairingDecorationFlatten n P D) = P := by
  classical
  apply Subtype.ext
  apply Finpartition.ext
  rw [wickPairingOfLabeling_parts]
  ext b
  constructor
  · intro hb
    obtain ⟨r, _, hr⟩ := mem_image.mp hb
    rw [wickPairingDecoration_row] at hr
    exact hr ▸ (D.1 r).prop
  · intro hb
    let a : P.val.parts := ⟨b, hb⟩
    refine mem_image.mpr ⟨D.1.symm a, mem_univ _, ?_⟩
    rw [wickPairingDecoration_row, Equiv.apply_symm_apply]

/-- At a fixed underlying pairing, flattening loses no decoration data. -/
theorem wickPairingDecorationFlatten_injective (n : ℕ) (P : WickPairing (2 * n)) :
    Function.Injective (wickPairingDecorationFlatten n P) := by
  classical
  rintro ⟨d, f⟩ ⟨e, g⟩ he
  have hde : d = e := by
    apply Equiv.ext
    intro r
    apply Subtype.ext
    rw [← wickPairingDecoration_row n P (d, f) r,
      ← wickPairingDecoration_row n P (e, g) r, he]
  subst e
  have hfg : f = g := by
    funext b
    obtain ⟨r, rfl⟩ := d.surjective b
    apply Equiv.ext
    intro t
    apply Subtype.ext
    have h := congrArg (fun k : (Fin n × Fin 2) ≃ Fin (2 * n) =>
      k (r, t)) he
    change (f (d r) t).val = (g (d r) t).val at h
    exact h
  subst g
  rfl

/-- All endpoint labelings are in bijection with actual unordered pairings,
with an ordering of their blocks and an orientation of every block. -/
def wickPairingLabelingEquiv (n : ℕ) :
    (Σ P : WickPairing (2 * n), WickPairingDecoration n P) ≃
      ((Fin n × Fin 2) ≃ Fin (2 * n)) := by
  apply Equiv.ofBijective (fun p => wickPairingDecorationFlatten n p.1 p.2)
  constructor
  · rintro ⟨P, D⟩ ⟨Q, E⟩ he
    change wickPairingDecorationFlatten n P D = wickPairingDecorationFlatten n Q E at he
    have hp : P = Q := by
      rw [← wickPairingOfDecorationFlatten n P D,
        ← wickPairingOfDecorationFlatten n Q E, he]
    subst Q
    have hd : D = E := wickPairingDecorationFlatten_injective n P he
    subst E
    rfl
  · intro e
    exact ⟨⟨wickPairingOfLabeling n e, wickPairingOfLabelingDecoration n e⟩,
      wickPairingOfLabeling_flatten n e⟩

/-- Cardinal identity with the actual constant fiber multiplicity. -/
theorem wickPairing_ordered_labeling_card (n : ℕ) :
    (2 * n).factorial =
      Fintype.card (WickPairing (2 * n)) * (n.factorial * 2 ^ n) := by
  classical
  have hc := Fintype.card_congr (wickPairingLabelingEquiv n)
  rw [Fintype.card_sigma] at hc
  simp_rw [wickPairingDecoration_card] at hc
  have he : (Fin n × Fin 2) ≃ Fin (2 * n) :=
    Fintype.equivOfCardEq (by simp [mul_comm])
  rw [Fintype.card_equiv he] at hc
  simpa [Fintype.card_prod, mul_comm] using hc.symm

end ProSto.Gaussian
