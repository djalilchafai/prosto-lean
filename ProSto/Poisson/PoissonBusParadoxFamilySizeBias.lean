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
  exact (PMF.uniformOfFintype (Σ i : Fin n, Fin (size i))).toMeasure

theorem poissonBusParadox_family_size_bias {n : ℕ} (size : Fin n → ℕ)
    [Nonempty (Σ i : Fin n, Fin (size i))] (i : Fin n) :
    IsProbabilityMeasure (poissonBusFamilyPersonLaw size) ∧
    poissonBusFamilyPersonLaw size {p | p.1=i}=
      (size i : ℝ≥0∞)/(∑ j : Fin n, size j : ℕ) := by
  classical
  letI : MeasurableSpace (Σ i : Fin n, Fin (size i)) := ⊤
  letI : MeasurableSingletonClass (Σ i : Fin n, Fin (size i)) := ⟨fun _ => trivial⟩
  unfold poissonBusFamilyPersonLaw
  constructor
  · infer_instance
  · rw [PMF.toMeasure_uniformOfFintype_apply
      {p : (Σ j : Fin n, Fin (size j)) | p.1=i} (Set.toFinite _).measurableSet]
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
    change (Fintype.card {p : (Σ j : Fin n, Fin (size j)) // p.1=i} : ℝ≥0∞)/
      (Fintype.card (Σ j : Fin n, Fin (size j)) : ℝ≥0∞)=_
    rw [hcard,Fintype.card_sigma]
    simp

end ProSto.Poisson
