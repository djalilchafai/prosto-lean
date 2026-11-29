import ProSto.Markov.AbsorptionFullSourceTheorem

/-! The shared finite-substitution proof for both absorption equations in
the sentence spanning lines 1259 and 1260 of the Markov chapter. -/

open Filter MeasureTheory
open scoped ENNReal Topology
namespace ProSto.Markov

/-- The two solutions are obtained by the same monotone iteration. Each
finite substitute is bounded by every candidate solution. The two limits
are the actual hit probability and the extended expected first entrance. -/
theorem absorption_parallel_finite_substitutions {E : Type*} [Countable E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (F : Set E) (a m : E → ℝ≥0∞)
    (ha : ∀ x ∈ F, a x = 1) (haStep : ∀ x ∉ F, a x = ∑' y, K x y * a y)
    (hm : ∀ x ∈ F, m x = 0) (hmStep : ∀ x ∉ F, m x = 1 + ∑' y, K x y * m y) :
    let A := finiteHittingRecurrence K F
    let M := finiteMeanHittingRecurrence K F
    (∀ n x, x ∉ F →
      A (n+1) x = (∑' y, K x y * A n y) ∧ M (n+1) x = 1 + ∑' y, K x y * M n y) ∧
    ∀ x, Monotone (fun n => A n x) ∧ Monotone (fun n => M n x) ∧
      (∀ n, A n x ≤ a x ∧ M n x ≤ m x) ∧
      Tendsto (fun n => A n x) atTop (𝓝 (sourceFirstHitProbability K hK F x)) ∧
      Tendsto (fun n => M n x) atTop (𝓝 (sourceFirstHitMean K hK F x)) ∧
      sourceFirstHitProbability K hK F x ≤ a x ∧ sourceFirstHitMean K hK F x ≤ m x := by
  have hF := (Set.to_countable F).measurableSet
  refine ⟨fun n x hx => ⟨finiteHittingRecurrence_step K F n x hx,
    finiteMeanHittingRecurrence_step K F n x hx⟩,fun x => ?_⟩
  have hA := finiteHittingRecurrence_monotone K hK F hF x
  have hM := finiteMeanHittingRecurrence_monotone K F x
  have hApr : sourceFirstHitProbability K hK F x = ⨆ n, finiteHittingRecurrence K F n x := by
    rw [sourceFirstHitProbability,← everHitSet_eq_firstHit_finite,
      homogeneousMarkovPathMeasure_everHit_eq_iSup_finiteHittingRecurrence K hK F hF x]
  have hMean : sourceFirstHitMean K hK F x = ⨆ n, finiteMeanHittingRecurrence K F n x := by
    rw [sourceFirstHitMean_eq_pathMean,← meanHittingRecurrenceLimit_eq_pathExpectation K hK F hF]
    rfl
  have hboundA := fun n => finiteHittingRecurrence_le_solution K F a ha haStep n x
  have hboundM := fun n => finiteMeanHittingRecurrence_le_solution K F m hm hmStep n x
  refine ⟨hA,hM,fun n => ⟨hboundA n,hboundM n⟩,?_,?_,?_,?_⟩
  · rw [hApr]
    exact tendsto_atTop_iSup hA
  · rw [hMean]
    exact tendsto_atTop_iSup hM
  · rw [hApr]
    exact iSup_le hboundA
  · rw [hMean]
    exact iSup_le hboundM

end ProSto.Markov
