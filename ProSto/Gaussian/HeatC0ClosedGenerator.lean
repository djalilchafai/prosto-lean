import ProSto.Gaussian.HeatC0IntegratedOperator

/-! The full heat generator is a genuinely closed operator on its norm-domain.
The graph is characterized by actual integrated-orbit identities. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty
noncomputable section
namespace ProSto.Gaussian

theorem heatC0Generator_iff_integral_identity {n : ℕ} (f g : HeatC0Space n) :
    HeatC0GeneratorHasValue f g ↔ ∀ t : ℝ, 0 ≤ t →
      heatC0IntegratedOperator n t g = heatC0RealOperator n t f-f := by
  exact ⟨fun hg t ht => hg.integral_orbit t ht,heatC0Generator_of_integral_identity⟩

theorem heatC0GeneratorGraph_isClosed (n : ℕ) :
    IsClosed (heatC0GeneratorGraph n : Set (HeatC0Space n × HeatC0Space n)) := by
  have he : (heatC0GeneratorGraph n : Set (HeatC0Space n × HeatC0Space n)) =
      ⋂ t : ℝ, ⋂ (_ht : 0 ≤ t),
        {p | heatC0IntegratedOperator n t p.2 = heatC0RealOperator n t p.1-p.1} := by
    ext p
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    exact heatC0Generator_iff_integral_identity p.1 p.2
  rw [he]
  apply isClosed_iInter
  intro t
  apply isClosed_iInter
  intro ht
  exact isClosed_eq ((heatC0IntegratedOperator n t).continuous.comp continuous_snd)
    (((heatC0RealOperator n t).continuous.comp continuous_fst).sub continuous_fst)

theorem heatC0ClassicalCoreGraph_closure_subset (n : ℕ) :
    closure (heatC0ClassicalCoreGraph n) ⊆ (heatC0GeneratorGraph n : Set _) :=
  closure_minimal (heatC0ClassicalCoreGraph_subset_generatorGraph n)
    (heatC0GeneratorGraph_isClosed n)

end ProSto.Gaussian
