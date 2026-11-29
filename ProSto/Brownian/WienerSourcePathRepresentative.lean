import ProSto.Brownian.WienerSourcePathSpace

/-! An almost-surely continuous raw process has an actual measurable
continuous-path representative on its original probability space. A single
measurable null cover is removed, without assuming ambient completeness. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem source_continuous_path_representative
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω)
    (B : ℝ≥0 → Ω → Fin d → ℝ) (hm : ∀ t, Measurable (B t))
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω)) :
    ∃ X : Ω → SourceWienerPath d, Measurable X ∧
      ∀ᵐ ω ∂P, ∀ t, X ω t=B t ω := by
  classical
  obtain ⟨S,hbad,hS,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  have hcont (ω : Ω) (hω : ω∉S) : Continuous (fun t => B t ω) := by
    by_contra hn
    exact hω (hbad hn)
  let X : Ω → SourceWienerPath d := fun ω => if hω : ω∈S then 0 else ⟨fun t => B t ω,hcont ω hω⟩
  refine ⟨X,ContinuousMap.measurable_iff_eval.mpr (fun t => ?_),?_⟩
  · have he : (fun ω => X ω t)=Sᶜ.indicator (B t) := by
      funext ω
      by_cases hω : ω∈S <;> simp [X,hω,Set.indicator]
    rw [he]
    exact (hm t).indicator hS.compl
  · have hgood : ∀ᵐ ω ∂P, ω∉S := by
      rw [ae_iff]
      simpa using hnull
    filter_upwards [hgood] with ω hω
    intro t
    simp [X,hω]

end ProSto.Brownian
