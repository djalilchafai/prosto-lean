import ProSto.Markov.KolmogorovFullSourceTheorem

/-! The Kolmogorov theorem with the positive edge count printed in the course. -/
open MeasureTheory
open scoped ENNReal
namespace ProSto.Markov

theorem printed_cycle_product_criterion {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E] [DecidableEq E] (K : E → E → ℝ≥0∞)
    (rows : ∀ x, ∑' y, K x y = 1) (irr : SourceCycleIrreducible K)
    (symm : ∀ x y, 0 < K x y ↔ 0 < K y x) :
    ((∃ μ : Measure E, SourceReversibleMeasure K μ) ↔
      ∀ (n : ℕ) (a : Fin (n + 2) → E), a (Fin.last (n + 1)) = a 0 →
        (∏ i : Fin (n + 1), K (a i.castSucc) (a i.succ)) =
          ∏ i : Fin (n + 1), K (a i.succ) (a i.castSucc)) ∧
    ∀ μ ν : Measure E, SourceReversibleMeasure K μ → SourceReversibleMeasure K ν →
      ∃ c : ℝ≥0∞, 0 < c ∧ c ≠ ⊤ ∧ μ = c • ν := by
  have h := kolmogorov_full_source_theorem K rows irr symm
  exact ⟨h.1.trans (sourceKernelCycles_iff_printed K), h.2⟩

end ProSto.Markov
