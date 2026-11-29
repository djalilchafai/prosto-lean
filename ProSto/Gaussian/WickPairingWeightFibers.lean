import ProSto.Gaussian.WickPairingLabelingEquivalence
import ProSto.Gaussian.WickCovariancePolynomialExpansion

/-! Source `wick`: symmetric covariance products are constant on each actual
ordering-and-orientation fiber. -/
noncomputable section
namespace ProSto.Gaussian
open Finset

/-- Orientation does not change a symmetric two-endpoint covariance factor. -/
theorem wick_block_orientation_weight {m : ℕ} (b : Finset (Fin m))
    (e : Fin 2 ≃ b) (C : Fin m → Fin m → ℝ) (hsym : ∀ i j, C i j = C j i) :
    C (e 0).val (e 1).val =
      if hb : b.Nonempty then C (b.min' hb) (b.max' hb) else 0 := by
  classical
  have hn : b.Nonempty := ⟨(e 0).val, (e 0).prop⟩
  rw [dite_eq_left hn]
  have hb : b = {(e 0).val, (e 1).val} := by
    ext a
    constructor
    · intro ha
      obtain ⟨t, ht⟩ := e.surjective ⟨a, ha⟩
      have hv := congrArg Subtype.val ht
      fin_cases t
      · change (e 0).val = a at hv
        exact mem_insert.mpr (Or.inl hv.symm)
      · change (e 1).val = a at hv
        exact mem_insert.mpr (Or.inr (mem_singleton.mpr hv.symm))
    · intro ha
      rcases mem_insert.mp ha with h | h
      · exact h ▸ (e 0).prop
      · have h' := mem_singleton.mp h
        exact h' ▸ (e 1).prop
  have hmin : b.min' hn = min (e 0).val (e 1).val := by
    apply (min'_eq_iff b hn _).mpr
    constructor
    · rcases min_choice (e 0).val (e 1).val with h | h
      · rw [h]; exact (e 0).prop
      · rw [h]; exact (e 1).prop
    · intro a ha
      rw [hb] at ha
      rcases mem_insert.mp ha with h | h
      · rw [h]; exact min_le_left _ _
      · rw [mem_singleton.mp h]; exact min_le_right _ _
  have hmax : b.max' hn = max (e 0).val (e 1).val := by
    apply (max'_eq_iff b hn _).mpr
    constructor
    · rcases max_choice (e 0).val (e 1).val with h | h
      · rw [h]; exact (e 0).prop
      · rw [h]; exact (e 1).prop
    · intro a ha
      rw [hb] at ha
      rcases mem_insert.mp ha with h | h
      · rw [h]; exact le_max_left _ _
      · rw [mem_singleton.mp h]; exact le_max_right _ _
  rw [hmin, hmax]
  rcases le_total (e 0).val (e 1).val with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]
    exact hsym _ _

/-- Every decorated labeling has the weight of its underlying unordered pairing. -/
theorem wickPairingDecorationFlatten_weight (n : ℕ) (P : WickPairing (2*n))
    (D : WickPairingDecoration n P) (C : Fin (2*n) → Fin (2*n) → ℝ)
    (hsym : ∀ i j, C i j = C j i) :
    wickOrderedPairWeight n C (wickPairingDecorationFlatten n P D) =
      wickPairingWeight P C := by
  classical
  unfold wickOrderedPairWeight
  simp_rw [wickPairingDecorationFlatten_apply]
  have he (r : Fin n) := wick_block_orientation_weight (D.1 r).val (D.2 (D.1 r)) C hsym
  simp_rw [he]
  unfold wickPairingWeight
  exact (D.1.prod_comp (fun b : P.val.parts =>
    if hb : b.val.Nonempty then C (b.val.min' hb) (b.val.max' hb) else 0)).trans
      (Finset.prod_coe_sort P.val.parts (fun b : Finset (Fin (2*n)) =>
        if hb : b.Nonempty then C (b.min' hb) (b.max' hb) else 0))

/-- The weighted source fiber multiplicity, for actual unordered pairings. -/
theorem wickCovariancePolynomial_squarefree_pairings (n : ℕ)
    (C : Fin (2*n) → Fin (2*n) → ℝ) (hsym : ∀ i j, C i j = C j i) :
    (wickCovariancePolynomial C ^ n).coeff (wickSquarefreeExponent (2*n)) =
      (n.factorial * 2 ^ n : ℕ) *
        ∑ P : WickPairing (2*n), wickPairingWeight P C := by
  classical
  rw [wickCovariancePolynomial_squarefree_ordered]
  have he := (wickPairingLabelingEquiv n).sum_comp
    (fun e : (Fin n × Fin 2) ≃ Fin (2*n) => wickOrderedPairWeight n C e)
  rw [← he]
  change (∑ d : Σ P : WickPairing (2*n), WickPairingDecoration n P,
    wickOrderedPairWeight n C (wickPairingDecorationFlatten n d.1 d.2)) = _
  rw [Fintype.sum_sigma]
  simp_rw [wickPairingDecorationFlatten_weight n _ _ C hsym]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, wickPairingDecoration_card]
  rw [Finset.mul_sum]

end ProSto.Gaussian
