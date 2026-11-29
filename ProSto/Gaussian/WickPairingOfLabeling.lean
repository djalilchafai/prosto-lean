import ProSto.Gaussian.WickPairingDecorations

/-!
# An endpoint labeling determines a genuine pairing

Source: `ch-gaussiennes.tex:wick`, ordered pairs partition all the labels.
The pairing is constructed from the images of the two endpoints in each row.
-/
noncomputable section
namespace ProSto.Gaussian
open Finset

/-- The unordered endpoints of one labeled row. -/
def wickLabelingRow (n : ℕ) (e : (Fin n × Fin 2) ≃ Fin (2 * n)) (r : Fin n) :
    Finset (Fin (2 * n)) :=
  univ.image (fun t : Fin 2 => e (r, t))

theorem wickLabelingRow_card (n : ℕ) (e : (Fin n × Fin 2) ≃ Fin (2 * n)) (r : Fin n) :
    (wickLabelingRow n e r).card = 2 := by
  classical
  rw [wickLabelingRow, card_image_of_injective]
  · simp
  · intro t u h
    exact (Prod.mk.inj (e.injective h)).2

theorem wickLabelingRow_injective (n : ℕ) (e : (Fin n × Fin 2) ≃ Fin (2 * n)) :
    Function.Injective (wickLabelingRow n e) := by
  classical
  intro r s h
  have hm : e (r, (0 : Fin 2)) ∈ wickLabelingRow n e s := by
    rw [← h]
    exact mem_image.mpr ⟨0, mem_univ _, rfl⟩
  obtain ⟨t, _, ht⟩ := mem_image.mp hm
  exact (Prod.mk.inj (e.injective ht)).1.symm

/-- The partition whose blocks are the labeled rows. -/
def wickPairingOfLabeling (n : ℕ) (e : (Fin n × Fin 2) ≃ Fin (2 * n)) :
    WickPairing (2 * n) := by
  classical
  let parts := univ.image (wickLabelingRow n e)
  have hu (a : Fin (2 * n)) : ∃! b ∈ parts, a ∈ b := by
    let r := (e.symm a).1
    let t := (e.symm a).2
    refine ⟨wickLabelingRow n e r, ⟨mem_image.mpr ⟨r, mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · exact mem_image.mpr ⟨t, mem_univ _, e.apply_symm_apply a⟩
    · intro b hb
      obtain ⟨s, _, rfl⟩ := mem_image.mp hb.1
      obtain ⟨u, _, hu⟩ := mem_image.mp hb.2
      have he : (s, u) = e.symm a := by
        apply e.injective
        simpa using hu
      exact congrArg (wickLabelingRow n e) (congrArg Prod.fst he)
  have hne : ∅ ∉ parts := by
    intro h
    obtain ⟨r, _, hr⟩ := mem_image.mp h
    have hc := wickLabelingRow_card n e r
    rw [hr] at hc
    simp at hc
  refine ⟨Finpartition.ofExistsUnique parts (fun _ _ => subset_univ _) (fun a _ => hu a) hne, ?_⟩
  intro b hb
  obtain ⟨r, _, rfl⟩ := mem_image.mp hb
  exact wickLabelingRow_card n e r

@[simp] theorem wickPairingOfLabeling_parts (n : ℕ)
    (e : (Fin n × Fin 2) ≃ Fin (2 * n)) :
    (wickPairingOfLabeling n e).val.parts = univ.image (wickLabelingRow n e) := rfl

/-- The original row labels provide an ordering of the constructed blocks. -/
def wickPairingOfLabelingOrder (n : ℕ) (e : (Fin n × Fin 2) ≃ Fin (2 * n)) :
    Fin n ≃ (wickPairingOfLabeling n e).val.parts := by
  classical
  apply Equiv.ofBijective (fun r => ⟨wickLabelingRow n e r, mem_image.mpr ⟨r, mem_univ _, rfl⟩⟩)
  constructor
  · intro r s h
    exact wickLabelingRow_injective n e (congrArg Subtype.val h)
  · intro b
    obtain ⟨r, _, hr⟩ := mem_image.mp b.prop
    exact ⟨r, Subtype.ext hr⟩

/-- Orienting each constructed block by its original endpoint labels. -/
def wickPairingOfLabelingOrientation (n : ℕ) (e : (Fin n × Fin 2) ≃ Fin (2 * n))
    (b : (wickPairingOfLabeling n e).val.parts) : Fin 2 ≃ b.val := by
  classical
  let ord := wickPairingOfLabelingOrder n e
  let r := ord.symm b
  have hr : wickLabelingRow n e r = b.val := congrArg Subtype.val (ord.apply_symm_apply b)
  let f : Fin 2 → b.val := fun t =>
    ⟨e (r, t), by rw [← hr]; exact mem_image.mpr ⟨t, mem_univ _, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro t u h
    exact (Prod.mk.inj (e.injective (congrArg Subtype.val h))).2
  · intro a
    have hm : a.val ∈ wickLabelingRow n e r := by rw [hr]; exact a.prop
    obtain ⟨t, _, ht⟩ := mem_image.mp hm
    exact ⟨t, Subtype.ext ht⟩

/-- The canonical decoration of the pairing recovered from a labeling. -/
def wickPairingOfLabelingDecoration (n : ℕ) (e : (Fin n × Fin 2) ≃ Fin (2 * n)) :
    WickPairingDecoration n (wickPairingOfLabeling n e) :=
  ⟨wickPairingOfLabelingOrder n e, wickPairingOfLabelingOrientation n e⟩

/-- Flattening recovers the actual labeling, not merely the same partition. -/
theorem wickPairingOfLabeling_flatten (n : ℕ) (e : (Fin n × Fin 2) ≃ Fin (2 * n)) :
    wickPairingDecorationFlatten n (wickPairingOfLabeling n e)
      (wickPairingOfLabelingDecoration n e) = e := by
  apply Equiv.ext
  rintro ⟨r, t⟩
  rw [wickPairingDecorationFlatten_apply]
  change e ((wickPairingOfLabelingOrder n e).symm ((wickPairingOfLabelingOrder n e) r), t) = e (r, t)
  rw [Equiv.symm_apply_apply]

end ProSto.Gaussian
