import ProSto.Poisson.OrderStatisticsUniformAdjacentProjection

/-! Integrating all coordinates other than an actual adjacent pair. The
slice measure is derived from the explicit sorting chamber, including
empty lower/upper blocks. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem orderStatisticsUniform_inner_slice_integral (a b : ℕ) (p : ℝ × ℝ)
    (c : ℝ≥0∞) :
    (∫⁻ q : (Fin a → ℝ) × (Fin b → ℝ),
      (poissonUniformSimplex (a+(b+2)) 1).indicator (fun _ => c)
        (orderStatisticsUniformPairParametrization a b (p,q)) ∂volume) =
    orderStatisticsUniformPairSupport.indicator (fun p => c *
      volume (orderStatisticsUniformIntervalSimplex a 0 p.1) *
      volume (orderStatisticsUniformIntervalSimplex b p.2 1)) p := by
  classical
  by_cases hp : p ∈ orderStatisticsUniformPairSupport
  · rw [Set.indicator_of_mem hp]
    let A := orderStatisticsUniformIntervalSimplex a 0 p.1
    let B := orderStatisticsUniformIntervalSimplex b p.2 1
    have hA := orderStatisticsUniformIntervalSimplex_measurable a 0 p.1
    have hB := orderStatisticsUniformIntervalSimplex_measurable b p.2 1
    have he (q : (Fin a → ℝ) × (Fin b → ℝ)) :
        (poissonUniformSimplex (a+(b+2)) 1).indicator (fun _ => c)
          (orderStatisticsUniformPairParametrization a b (p,q)) =
        (A ×ˢ B).indicator (fun _ => c) q := by
      by_cases hq : q ∈ A ×ˢ B
      · have hs := (orderStatisticsUniform_parametrization_slice a b p q.1 q.2).mpr
          ⟨hp,hq.1,hq.2⟩
        simp only [Set.indicator_of_mem hs,Set.indicator_of_mem hq]
      · have hs : orderStatisticsUniformPairParametrization a b (p,q) ∉
            poissonUniformSimplex (a+(b+2)) 1 := by
          intro hs
          have hh := (orderStatisticsUniform_parametrization_slice a b p q.1 q.2).mp hs
          exact hq ⟨hh.2.1,hh.2.2⟩
        simp only [Set.indicator_of_notMem hs,Set.indicator_of_notMem hq]
    simp_rw [he]
    rw [lintegral_indicator (hA.prod hB),lintegral_const]
    simp only [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
    change c * ((volume : Measure (Fin a → ℝ)).prod volume) (A ×ˢ B) = _
    rw [Measure.prod_prod]
    exact (mul_assoc _ _ _).symm
  · rw [Set.indicator_of_notMem hp]
    have hz (q : (Fin a → ℝ) × (Fin b → ℝ)) :
        orderStatisticsUniformPairParametrization a b (p,q) ∉
          poissonUniformSimplex (a+(b+2)) 1 := fun hs =>
      hp ((orderStatisticsUniform_parametrization_slice a b p q.1 q.2).mp hs).1
    simp only [Set.indicator_of_notMem (hz _),lintegral_zero]

theorem orderStatisticsUniform_slice_integral (a b : ℕ)
    (f : (ℝ × ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, (poissonUniformSimplex (a+(b+2)) 1).indicator
      (fun w => f (orderStatisticsUniformAdjacent a b w)) w ∂volume) =
    ∫⁻ p, orderStatisticsUniformPairSupport.indicator (fun p => f p *
      volume (orderStatisticsUniformIntervalSimplex a 0 p.1) *
      volume (orderStatisticsUniformIntervalSimplex b p.2 1)) p ∂volume := by
  let e := orderStatisticsUniformPairParametrization a b
  let F := (poissonUniformSimplex (a+(b+2)) 1).indicator
    (fun w => f (orderStatisticsUniformAdjacent a b w))
  have hF : Measurable F := (hf.comp (orderStatisticsUniformAdjacent_measurable a b)).indicator
    (poissonUniformSimplex_measurable _ _)
  have he := orderStatisticsUniformPairParametrization_preserves_volume a b
  rw [← he.lintegral_comp hF]
  change (∫⁻ z, F (e z) ∂((volume : Measure (ℝ × ℝ)).prod volume)) = _
  rw [lintegral_prod (fun z => F (e z)) (hF.comp e.measurable).aemeasurable]
  apply lintegral_congr
  intro p
  have heq (q : (Fin a → ℝ) × (Fin b → ℝ)) : F (e (p,q)) =
      (poissonUniformSimplex (a+(b+2)) 1).indicator (fun _ => f p)
        (orderStatisticsUniformPairParametrization a b (p,q)) := by
    by_cases hs : orderStatisticsUniformPairParametrization a b (p,q) ∈
        poissonUniformSimplex (a+(b+2)) 1
    · simp only [F,e,Set.indicator_of_mem hs,orderStatisticsUniformAdjacent_parametrization]
    · simp only [F,e,Set.indicator_of_notMem hs]
  simp_rw [heq]
  have hh := orderStatisticsUniform_inner_slice_integral a b p (f p)
  by_cases hp : p ∈ orderStatisticsUniformPairSupport
  · simpa only [Set.indicator_of_mem hp] using hh
  · simpa only [Set.indicator_of_notMem hp] using hh

end ProSto.Poisson
