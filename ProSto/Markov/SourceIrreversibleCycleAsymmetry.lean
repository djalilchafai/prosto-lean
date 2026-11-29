import ProSto.Markov.KolmogorovFullSourceTheorem

/-! A witness to failure of Kolmogorov's cycle criterion on the original kernel. -/
open MeasureTheory
open scoped ENNReal
namespace ProSto.Markov

theorem irreversible_iff_asymmetric_closed_walk {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Countable E] [DecidableEq E] (K : E → E → ℝ≥0∞)
    (rows : ∀ x, ∑' y, K x y = 1) (irr : SourceCycleIrreducible K)
    (symm : ∀ x y, 0 < K x y ↔ 0 < K y x) :
    (¬ ∃ μ : Measure E, SourceReversibleMeasure K μ) ↔
      ∃ (n : ℕ) (a : Fin (n + 2) → E), a (Fin.last (n + 1)) = a 0 ∧
        (∏ i : Fin (n + 1), K (a i.castSucc) (a i.succ)) ≠
          ∏ i : Fin (n + 1), K (a i.succ) (a i.castSucc) := by
  rw [(kolmogorov_full_source_theorem K rows irr symm).1, sourceKernelCycles_iff_printed]
  push Not
  rfl

end ProSto.Markov
