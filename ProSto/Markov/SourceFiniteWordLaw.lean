import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! A finite vector of observations in a countable state space is determined
in law by its word probabilities (`ch-markov.tex`, lines 86–89). -/

open MeasureTheory

namespace ProSto.Markov

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [MeasurableSpace E] [MeasurableSingletonClass E]

private theorem finiteWordLaw_singleton (P : Measure Ω) (X : ℕ → Ω → E)
    (hX : ∀ n, Measurable (X n)) (m : ℕ) (x : Fin (m + 1) → E) :
    P.map (fun ω (i : Fin (m + 1)) => X i ω) {x} =
      P {ω | ∀ i : Fin (m + 1), X i ω = x i} := by
  rw [Measure.map_apply (measurable_pi_iff.mpr fun (i : Fin (m + 1)) => hX i) (measurableSet_singleton x)]
  congr 1
  ext ω
  exact funext_iff

/-- At a fixed horizon, two countable-state observation vectors have the same
law exactly when all their finite-word probabilities agree. -/
theorem finiteWordLaw_eq_iff [Countable E] (P : Measure Ω) (Q : Measure Ω')
    (X : ℕ → Ω → E) (Y : ℕ → Ω' → E) (hX : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n)) (m : ℕ) :
    P.map (fun ω (i : Fin (m + 1)) => X i ω) =
      Q.map (fun ω (i : Fin (m + 1)) => Y i ω) ↔
      ∀ x : Fin (m + 1) → E, P {ω | ∀ i : Fin (m + 1), X i ω = x i} = Q {ω | ∀ i : Fin (m + 1), Y i ω = x i} := by
  constructor
  · intro h x
    rw [← finiteWordLaw_singleton P X hX m x, ← finiteWordLaw_singleton Q Y hY m x, h]
  · intro h
    apply Measure.ext_of_singleton
    intro x
    rw [finiteWordLaw_singleton P X hX, finiteWordLaw_singleton Q Y hY]
    exact h x

end ProSto.Markov
