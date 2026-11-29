import ProSto.Markov.KolmogorovFullSourceTheorem
import ProSto.Markov.ReversibleFinitePathWeights

/-! Detailed balance for the chapter's (possibly infinite) measures and
the equivalent reversal identities for their finite state-word weights. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

theorem reversible_measure_pair_balance (K : E → E → ℝ≥0∞) (μ : Measure E)
    (finiteAtoms : ∀ x, μ {x} ≠ ⊤) (nonzero : μ ≠ 0) :
    SourceReversibleMeasure K μ ↔ ∀ x y, μ {x} * K x y = μ {y} * K y x :=
  ⟨fun h => h.2.2, fun h => ⟨finiteAtoms, nonzero, h⟩⟩

theorem reversible_measure_finite_word_iff (K : E → E → ℝ≥0∞) (μ : Measure E)
    (finiteAtoms : ∀ x, μ {x} ≠ ⊤) (nonzero : μ ≠ 0) :
    SourceReversibleMeasure K μ ↔
      ∀ (n : ℕ) (w : Fin (n+1) → E),
        μ {w 0} * (∏ i : Fin n, K (w i.castSucc) (w i.succ)) =
          μ {w (Fin.last n)} * (∏ i : Fin n, K (w i.succ) (w i.castSucc)) := by
  constructor
  · intro h
    exact sourceDetailedBalance_chain_product _ _ h.2.2
  · intro words
    apply (reversible_measure_pair_balance K μ finiteAtoms nonzero).mpr
    intro x y
    simpa [Fin.prod_univ_succ] using words 1 ![x,y]

end ProSto.Markov
