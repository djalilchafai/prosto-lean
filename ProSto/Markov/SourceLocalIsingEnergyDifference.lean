import ProSto.Markov.SourceFiniteLatticeIsingLaw

/-! Only changed spins and their incident bonds enter an Ising energy difference. -/
open MeasureTheory
noncomputable section
namespace ProSto.Markov
variable {d : ℕ}

theorem ising_local_energy_and_gibbs_ratio (Λ : Finset (Fin d → ℤ)) (h : ℝ)
    (x y : Λ → Bool) (S : Finset Λ) (same : ∀ i, i ∉ S → x i = y i) :
    let edges := (isingBonds Λ).filter (fun p => p.1 ∈ S ∨ p.2 ∈ S)
    let Δ := (∑ p ∈ edges, (isingSpin (y p.1)*isingSpin (y p.2)-isingSpin (x p.1)*isingSpin (x p.2))) -
      h * ∑ i ∈ S, (isingSpin (y i)-isingSpin (x i))
    latticeIsingEnergy Λ h y - latticeIsingEnergy Λ h x = Δ ∧
      (gibbsMeasure (latticeIsingEnergy Λ h)).real {x} / (gibbsMeasure (latticeIsingEnergy Λ h)).real {y} =
        Real.exp Δ := by
  classical
  intro edges Δ
  have e : (∑ p ∈ isingBonds Λ, (isingSpin (y p.1)*isingSpin (y p.2)-isingSpin (x p.1)*isingSpin (x p.2))) =
      ∑ p ∈ edges, (isingSpin (y p.1)*isingSpin (y p.2)-isingSpin (x p.1)*isingSpin (x p.2)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro p hp hn
    have no : ¬ (p.1 ∈ S ∨ p.2 ∈ S) := fun q => hn (Finset.mem_filter.mpr ⟨hp,q⟩)
    rw [same _ (fun hi => no (.inl hi)),same _ (fun hi => no (.inr hi)),sub_self]
  have s : (∑ i : Λ, (isingSpin (y i)-isingSpin (x i))) = ∑ i ∈ S, (isingSpin (y i)-isingSpin (x i)) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [same _ hi,sub_self])
  have energy : latticeIsingEnergy Λ h y - latticeIsingEnergy Λ h x = Δ := by
    dsimp only [Δ,latticeIsingEnergy]
    rw [←e,←s,Finset.sum_sub_distrib,Finset.sum_sub_distrib];ring
  exact ⟨energy,((gibbs_energy_order_and_ratio _ (hasSum_fintype _).summable x y).2.2).trans
    (congrArg Real.exp energy)⟩
end ProSto.Markov
