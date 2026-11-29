import ProSto.Gaussian.WickPairingCardinality
import Mathlib.Data.Finset.Sort

/-! The canonical numbering of unordered Wick pairings and the three
four-label pairings in `ch-gaussiennes.tex`, lines 579–582. -/

open Finset

noncomputable section
namespace ProSto.Gaussian

/-- Orienting the endpoints increasingly and sorting the first endpoints
strictly increasingly gives a unique ordering and orientation of all pairs. -/
theorem wick_pairing_unique_increasing_numbering (n : ℕ) (P : WickPairing (2 * n)) :
    ∃! D : WickPairingDecoration n P,
      (∀ b, StrictMono (D.2 b)) ∧ StrictMono (fun r => (D.2 (D.1 r) 0).val) := by
  classical
  let orient (b : P.val.parts) := b.val.orderIsoOfFin (P.prop b.val b.prop)
  let lower (b : P.val.parts) := (orient b 0).val
  have hinj : Function.Injective lower := by
    intro a b hab
    apply Subtype.ext
    have hb : lower b ∈ b.val := (orient b 0).prop
    exact P.val.eq_of_mem_parts a.prop b.prop (orient a 0).prop (by
      change lower a ∈ b.val
      rw [hab]
      exact hb)
  let minima := Finset.univ.image lower
  let toMin (b : P.val.parts) : minima :=
    ⟨lower b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩⟩
  have hbij : Function.Bijective toMin := by
    constructor
    · exact fun _ _ heq => hinj (congrArg Subtype.val heq)
    · rintro ⟨k, hk⟩
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hk
      exact ⟨b, Subtype.ext hb⟩
  let e := Equiv.ofBijective toMin hbij
  have hcard : minima.card = n := by
    simpa [minima, Finset.card_image_of_injective _ hinj] using wickPairing_card_parts n P
  let sorted := minima.orderIsoOfFin hcard
  let blocks := sorted.toEquiv.trans e.symm
  let D : WickPairingDecoration n P := (blocks, fun b => (orient b).toEquiv)
  have hs : StrictMono (fun r : Fin n => lower (blocks r)) := by
    have hb (r : Fin n) : lower (blocks r) = (sorted r).val :=
      congrArg Subtype.val (e.apply_symm_apply (sorted r))
    simpa only [hb] using (show StrictMono (fun r => (sorted r).val) from sorted.strictMono)
  refine ⟨D, ⟨fun b => (orient b).strictMono, hs⟩, ?_⟩
  rintro ⟨order, ends⟩ ⟨he, ho⟩
  have hends : ends = fun b => (orient b).toEquiv := by
    funext b
    apply Equiv.ext
    intro t
    have heq := ((he b).range_inj_of_wellFoundedLT (orient b).strictMono).mp
      (by rw [(ends b).surjective.range_eq, (orient b).surjective.range_eq])
    exact congrFun heq t
  subst ends
  have ho' : StrictMono (lower ∘ order) := ho
  have hs' : StrictMono (lower ∘ blocks) := hs
  have heq := (ho'.range_inj_of_wellFoundedLT hs').mp (by
    rw [Set.range_comp, Set.range_comp, order.surjective.range_eq, blocks.surjective.range_eq])
  exact Prod.ext (Equiv.ext (fun r => hinj (congrFun heq r))) rfl

private def fourLabelParts : Fin 3 → Finset (Finset (Fin 4)) :=
  ![{{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}, {{0, 3}, {1, 2}}]

private def fourLabelPairing (i : Fin 3) : WickPairing 4 :=
  ⟨Finpartition.ofExistsUnique (fourLabelParts i) (fun _ _ => subset_univ _)
    (by fin_cases i <;> intro a ha <;> fin_cases a <;>
      simp [fourLabelParts, ExistsUnique, eq_comm]) (by fin_cases i <;> decide),
    by
      change ∀ b ∈ fourLabelParts i, b.card = 2
      fin_cases i <;> decide⟩

/-- The three printed unordered pairings exhaust the four labels. Here the
printed labels 1,2,3,4 are represented by 0,1,2,3 in Fin 4. -/
theorem wick_pairing_four_parts :
    (Finset.univ.image (fun P : WickPairing 4 => P.val.parts)) =
      { {{0, 1}, {2, 3}}, {{0, 2}, {1, 3}}, {{0, 3}, {1, 2}} } := by
  classical
  have hi : Function.Injective fourLabelPairing := by
    intro i j hij
    have he := congrArg (fun p : WickPairing 4 => p.val.parts) hij
    change fourLabelParts i = fourLabelParts j at he
    exact (show Function.Injective fourLabelParts by decide) he
  have hc : Fintype.card (WickPairing 4) = 3 := by
    simpa [Nat.doubleFactorial] using wickPairing_card 2
  have hs := ((Fintype.bijective_iff_injective_and_card fourLabelPairing).mpr
    ⟨hi, by simpa using hc.symm⟩).surjective
  ext A
  simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨P, rfl⟩
    obtain ⟨i, rfl⟩ := hs P
    fin_cases i <;> decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨fourLabelPairing 0, rfl⟩
    · exact ⟨fourLabelPairing 1, rfl⟩
    · exact ⟨fourLabelPairing 2, rfl⟩

end ProSto.Gaussian
