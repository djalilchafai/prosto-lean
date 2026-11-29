import ProSto.Markov.SourceBoltzmannGibbsLaw

/-! Count each unordered nearest-neighbor bond once in the printed Ising energy. -/
open MeasureTheory
noncomputable section
namespace ProSto.Markov
variable {d : ℕ}

def isingBonds (Λ : Finset (Fin d → ℤ)) : Finset (Λ × Λ) :=
  Finset.univ.filter fun p =>
    (∑ i, (p.1.1 i - p.2.1 i).natAbs = 1) ∧ Fintype.equivFin Λ p.1 < Fintype.equivFin Λ p.2

def isingSpin (s : Bool) : ℝ := if s then 1 else -1

def latticeIsingEnergy (Λ : Finset (Fin d → ℤ)) (h : ℝ) (s : Λ → Bool) : ℝ :=
  (∑ p ∈ isingBonds Λ, isingSpin (s p.1) * isingSpin (s p.2)) - h * ∑ i, isingSpin (s i)

theorem lattice_ising_bonds (Λ : Finset (Fin d → ℤ)) (x y : Λ) :
    (((x,y) ∈ isingBonds Λ ∨ (y,x) ∈ isingBonds Λ) ↔
      ∑ i, (x.1 i - y.1 i).natAbs = 1) ∧
    ¬ ((x,y) ∈ isingBonds Λ ∧ (y,x) ∈ isingBonds Λ) := by
  have symm : ∀ i, (y.1 i - x.1 i).natAbs = (x.1 i - y.1 i).natAbs := by
    intro i
    rw [← Int.natAbs_neg,neg_sub]
  simp only [isingBonds,Finset.mem_filter,Finset.mem_univ,true_and,symm]
  constructor
  · constructor
    · rintro (h | h) <;> exact h.1
    · intro near
      have ne : x ≠ y := by
        intro eq
        simp [eq] at near
      rcases lt_or_gt_of_ne ((Fintype.equivFin Λ).injective.ne ne) with h | h
      · exact Or.inl ⟨near,h⟩
      · exact Or.inr ⟨near,h⟩
  · exact fun h => (lt_asymm h.1.2 h.2.2)

theorem lattice_ising_gibbs_law (Λ : Finset (Fin d → ℤ)) (h : ℝ) :
    (∀ s : Bool, isingSpin s = -1 ∨ isingSpin s = 1) ∧
    (∀ t : ℝ, t = -1 ∨ t = 1 → ∃ s : Bool, isingSpin s = t) ∧
    IsProbabilityMeasure (gibbsMeasure (latticeIsingEnergy Λ h)) ∧
    ∀ s : Λ → Bool, (gibbsMeasure (latticeIsingEnergy Λ h)).real {s} =
      Real.exp (-((∑ p ∈ isingBonds Λ, isingSpin (s p.1) * isingSpin (s p.2)) -
        h * ∑ i, isingSpin (s i))) / gibbsPartitionSum (latticeIsingEnergy Λ h) := by
  have law := gibbs_probability_and_atoms (latticeIsingEnergy Λ h) (hasSum_fintype _).summable
  refine ⟨fun s => by cases s <;> simp [isingSpin],?_,law.2.1,fun s => (law.2.2 s).1⟩
  rintro t (rfl | rfl)
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

end ProSto.Markov
