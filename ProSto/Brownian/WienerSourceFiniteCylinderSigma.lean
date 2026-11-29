import ProSto.Brownian.WienerSourcePathSpace

/-! The exact source generating family: finite strictly ordered time
cylinders, with arbitrary Borel sides. Singleton cylinders supply each
evaluation, and finite intersections are measurable. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def sourceWienerFiniteCylinders (d : ℕ) : Set (Set (SourceWienerPath d)) :=
  {A | ∃ (n : ℕ), 0<n ∧ ∃ u : Fin n → ℝ≥0, StrictMono u ∧
    ∃ D : Fin n → Set (Fin d → ℝ), (∀ i, MeasurableSet (D i)) ∧ A={w | ∀ i, w (u i)∈D i}}

theorem sourceWiener_finite_cylinders_generate (d : ℕ) :
    MeasurableSpace.generateFrom (sourceWienerFiniteCylinders d)=
      (inferInstance : MeasurableSpace (SourceWienerPath d)) := by
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro A ⟨n,hn,u,hu,D,hD,rfl⟩
    have he : {w : SourceWienerPath d | ∀ i, w (u i)∈D i}=
        ⋂ i, (sourceWienerEvaluation d (u i)) ⁻¹' D i := by ext w; simp [sourceWienerEvaluation]
    rw [he]
    exact MeasurableSet.iInter (fun i => (sourceWienerEvaluation_measurable d (u i)) (hD i))
  · rw [sourceWiener_cylindrical_sigma]
    apply iSup_le
    intro t
    have hm : Measurable[MeasurableSpace.generateFrom (sourceWienerFiniteCylinders d)] (sourceWienerEvaluation d t) := by
      intro S hS
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨1,by norm_num,fun _ => t,?_,fun _ => S,fun _ => hS,?_⟩
      · intro i j hij
        have he : i=j := Subsingleton.elim _ _
        exact False.elim ((ne_of_lt hij) he)
      · ext w
        simp [sourceWienerEvaluation]
    exact hm.comap_le

end ProSto.Brownian
