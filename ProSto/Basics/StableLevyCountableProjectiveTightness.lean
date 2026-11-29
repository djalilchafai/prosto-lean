import ProSto.Basics.StableLevyCountableProjectiveExtensions

/-! Tightness of the actual zero-filled finite extensions of a projective
probability family. Each coordinate law is one of two genuine fixed laws. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableLevyCountableFiniteExtension_coordinate
    (P : ∀ I : Finset ℕ, ProbabilityMeasure (I → ℝ))
    (hP : IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ) (fun I => (P I : Measure (I → ℝ))))
    (n k : ℕ) (hk : k ∈ Finset.range n) :
    (stableLevyCountableFiniteExtension P n : Measure (ℕ → ℝ)).map (fun x => x k) =
      (P {k} : Measure (({k} : Finset ℕ) → ℝ)).map (fun x => x ⟨k,Finset.mem_singleton_self k⟩) := by
  have hI : ({k} : Finset ℕ) ⊆ Finset.range n := by
    intro j hj
    simp only [Finset.mem_singleton] at hj
    simpa only [hj] using hk
  have hp := stableLevyCountableFiniteExtension_projection P hP {k} n hI
  let e : ({k} : Finset ℕ) := ⟨k,Finset.mem_singleton_self k⟩
  have hh := congrArg (fun Q : Measure (({k} : Finset ℕ) → ℝ) => Q.map (fun x => x e)) hp
  have hm : Measurable (({k} : Finset ℕ).restrict : (ℕ → ℝ) → (({k} : Finset ℕ) → ℝ)) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val)
  rw [Measure.map_map (measurable_pi_apply e) hm] at hh
  exact hh

theorem stableLevyCountableFiniteExtension_tight
    (P : ∀ I : Finset ℕ, ProbabilityMeasure (I → ℝ))
    (hP : IsProjectiveMeasureFamily (α := fun _ : ℕ => ℝ) (fun I => (P I : Measure (I → ℝ)))) :
    IsTightMeasureSet (Set.range (fun n => (stableLevyCountableFiniteExtension P n : Measure (ℕ → ℝ)))) := by
  apply stableLevy_countable_product_tight
  intro k
  let ν : Measure ℝ := (P {k} : Measure (({k} : Finset ℕ) → ℝ)).map
    (fun x => x ⟨k,Finset.mem_singleton_self k⟩)
  have ht : IsTightMeasureSet ({ν} ∪ {Measure.dirac (0 : ℝ)}) :=
    (isTightMeasureSet_singleton (μ := ν)).union (isTightMeasureSet_singleton (μ := Measure.dirac 0))
  apply ht.subset
  rintro Q ⟨κ,⟨n,rfl⟩,rfl⟩
  simp only [mem_union,mem_singleton_iff]
  by_cases hk : k ∈ Finset.range n
  · exact Or.inl (stableLevyCountableFiniteExtension_coordinate P hP n k hk)
  · exact Or.inr (stableLevyCountableFiniteExtension_coordinate_zero P n k hk)

end ProSto.Basics
