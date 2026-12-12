import ProSto.Markov.SourceInvariantMeasureNormalizationProof
import ProSto.Markov.SourceAbsorptionFiniteSubstitutions

/-! Finite-prefix lower bounds and their monotone limits in the two
minimality arguments compared in the French chapter, lines 1866–1868. -/
open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem occupation_and_absorption_finite_lower_bounds (K : E → E → ℝ≥0∞) (hr : ∀ x, ∑' y, K x y=1)
    (x y : E) (μ : Measure E) (hm : chapterInvariantMeasure K μ) (hx : μ {x}=1)
    (F : Set E) (z : E) (hz : z ∉ F) (a : E → ℝ≥0∞)
    (ha : ∀ i ∈ F, a i=1) (hs : ∀ i ∉ F, a i=∑' j, K i j * a j) :
    let q := fun n => ∑ j ∈ Finset.range n, actualReturnKilledMarginal K hr x j y
    let p := fun n : ℕ => (canonicalSourceLawFrom K hr z).measure {w | sourcePathFirstHit F w ≤ n}
    Monotone q ∧ (∀ n, q n ≤ μ {y}) ∧
      Tendsto q atTop (𝓝 (canonicalReturnOccupationWeight K hr x y)) ∧
      canonicalReturnOccupationWeight K hr x y ≤ μ {y} ∧
    Monotone p ∧ (∀ n, p n ≤ a z) ∧
      Tendsto p atTop (𝓝 (sourceFirstHitProbability K hr F z)) ∧ sourceFirstHitProbability K hr F z ≤ a z := by
  intro q p
  have hq (n : ℕ) : q n ≤ μ {y} := by
    dsimp only [q]; rw [Finset.sum_range]
    exact killedOccupation_prefix_le_invariant K x _ (actualReturnKilledMarginal_zero K hr x)
      (actualReturnKilledMarginal_succ K hr x) _ hm.2.2 hx n y
  have ltq : Tendsto q atTop (𝓝 (canonicalReturnOccupationWeight K hr x y)) := by
    rw [canonicalReturnOccupationWeight,meanVisits_eq_tsum_actualReturnKilledMarginal]
    exact CompleteLattice.summable.hasSum.tendsto_sum_nat
  have h := absorption_finite_substitution_and_limit K hr F a ha hs z hz
  have hp (n : ℕ) : p n ≤ a z := (h.1 n).2.2.2
  exact ⟨fun _ _ hnm => Finset.sum_le_sum_of_subset (Finset.range_mono hnm),hq,ltq,
    le_of_tendsto' ltq hq,h.2.1,hp,h.2.2.1,le_of_tendsto' h.2.2.1 hp⟩

end ProSto.Markov
