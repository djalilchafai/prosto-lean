import ProSto.Gaussian.ConditionalIndependenceSource

/-! The source definition at French lines 835–838 applies to all random
vectors. The Gaussian law and precision-matrix hypotheses enter later. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Gaussian

/-- For almost every predictor value, the conditional distribution of each
response coordinate is the corresponding marginal of the vector kernel.
Independence of the coordinates under that kernel is equivalent to the
conditional joint law being the product of their actual conditional laws. -/
theorem source_conditional_coordinate_product_definition
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (hX : Measurable X) (hY : Measurable Y) :
    (∀ᵐ x ∂P.map X, ∀ i, condDistrib (fun ω => Y ω i) X P x =
      (condDistrib Y X P x).map (fun y => y i)) ∧
    ((∀ᵐ x ∂P.map X, iIndepFun (fun i (y : EuclideanSpace ℝ (Fin q)) => y i)
      (condDistrib Y X P x)) ↔
      ∀ᵐ x ∂P.map X, (condDistrib Y X P x).map (fun y i => y i) =
        Measure.pi (fun i => condDistrib (fun ω => Y ω i) X P x)) := by
  have hmarg (i : Fin q) : ∀ᵐ x ∂P.map X, condDistrib (fun ω => Y ω i) X P x =
      (condDistrib Y X P x).map (fun y => y i) := by
    let π := fun y : EuclideanSpace ℝ (Fin q) => y i
    have hπ : Measurable π := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ).measurable
    filter_upwards [condDistrib_comp hX.aemeasurable hY.aemeasurable hπ] with x hx
    exact hx.trans (Kernel.map_apply _ hπ x)
  refine ⟨ae_all_iff.mpr hmarg,Filter.eventually_congr ?_⟩
  filter_upwards [ae_all_iff.mpr hmarg] with x hx
  rw [funext hx]
  exact euclidean_coordinate_independence_iff_product (condDistrib Y X P x)

end ProSto.Gaussian
