import Mathlib

/-! The final mathematical illustration1182–1186: uniform sampling of
individuals samples a family in proportion to its size. This is a separate
finite-population model, not an assumed description of the Poisson interval. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

def poissonBusFamilyPersonLaw {n : ℕ} (size : Fin n → ℕ)
    [Nonempty (Σ i : Fin n, Fin (size i))] :
    @Measure (Σ i : Fin n, Fin (size i)) ⊤ := by
  letI : MeasurableSpace (Σ i : Fin n, Fin (size i)) := ⊤
  exact Measure.uniformOfFinset (Finset.univ : Finset (Σ i : Fin n, Fin (size i)))

theorem poissonBusParadox_family_size_bias {n : ℕ} (size : Fin n → ℕ)
    [Nonempty (Σ i : Fin n, Fin (size i))] (i : Fin n) :
    IsProbabilityMeasure (poissonBusFamilyPersonLaw size) ∧
    poissonBusFamilyPersonLaw size {p | p.1=i}=
      (size i : ℝ≥0∞)/(∑ j : Fin n, size j : ℕ) := by
  classical
  let : MeasurableSpace (Σ i : Fin n, Fin (size i)) := ⊤
  let : MeasurableSingletonClass (Σ i : Fin n, Fin (size i)) := ⟨fun _ => trivial⟩
  unfold poissonBusFamilyPersonLaw
  have hne : (Finset.univ : Finset (Σ j : Fin n, Fin (size j))).card ≠ 0 :=
    Finset.card_ne_zero.mpr Finset.univ_nonempty
  constructor
  · constructor
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true_of_mem, implies_true]
    exact ENNReal.div_self (by exact_mod_cast hne) (ENNReal.natCast_ne_top _)
  · rw [Measure.uniformOfFinset_apply]
    have he : {p : (Σ j : Fin n, Fin (size j)) // p.1=i} ≃ Fin (size i) := {
      toFun := fun p => by
        rcases p with ⟨⟨j,k⟩,h⟩
        change j=i at h
        subst j
        exact k
      invFun := fun k => ⟨⟨i,k⟩,rfl⟩
      left_inv := by
        rintro ⟨⟨j,k⟩,h⟩
        change j=i at h
        subst j
        rfl
      right_inv := by intro k; rfl }
    have hcard : Fintype.card {p : (Σ j : Fin n, Fin (size j)) // p.1=i}=size i :=
      (Fintype.card_congr he).trans (Fintype.card_fin _)
    have hfil : (Finset.univ.filter (fun x : (Σ j : Fin n, Fin (size j)) =>
        x ∈ {p : (Σ j : Fin n, Fin (size j)) | p.1=i})).card = size i := by
      rw [← hcard, Fintype.card_subtype]
      rfl
    congr 2
    · convert hfil
    · simp [Finset.card_univ, Fintype.card_sigma]

end ProSto.Poisson
