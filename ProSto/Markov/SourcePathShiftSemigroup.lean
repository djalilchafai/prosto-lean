import Mathlib.Data.Stream.Init
import ProSto.Markov.SourceStrongMarkovFiniteEndpoint
import ProSto.Markov.SourceWeakMarkovComplete

/-! The path-space time shifts of `ch-markov.tex`, lines 653–664, and the
weak and strong Markov properties written with those same operators. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section
namespace ProSto.Markov

variable {Ω E : Type*}

/-- The operator θₘ on infinite paths is the usual stream operation dropping
the first m coordinates. -/
abbrev markovPathShift (m : ℕ) : (ℕ → E) → ℕ → E := Stream'.drop m

theorem markovPathShift_apply (m : ℕ) (w : ℕ → E) (n : ℕ) :
    markovPathShift m w n = w (m + n) := by
  change w (n + m) = w (m + n)
  rw [Nat.add_comm]

theorem markovPathShift_measurable [MeasurableSpace E] (m : ℕ) :
    Measurable (markovPathShift (E := E) m) :=
  measurable_pi_iff.mpr (fun n => measurable_pi_apply (n + m))

/-- Composition on paths is in the printed order, first θₘ and then θₙ. -/
theorem markovPathShift_semigroup (m n : ℕ) :
    markovPathShift (E := E) (m + n) = markovPathShift n ∘ markovPathShift m := by
  funext w
  exact (Stream'.drop_drop n m w).symm

theorem markovPathShift_trajectory (X : Ω → ℕ → E) (m : ℕ) :
    markovPathShift m ∘ X = fun ω n => X ω (m + n) := by
  funext ω n
  exact markovPathShift_apply m (X ω) n

variable [MeasurableSpace Ω] [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Under ordinary conditioning on Xₘ=x, θₘ(X) is a Markov chain on the
original sample space and is independent of the whole natural past at m. -/
theorem markovPathShift_weak (S : SourceMarkovProcess Ω E) (m : ℕ) (x : E)
    (hx : S.measure {ω | S.trajectory ω m = x} ≠ 0) :
    let Q := S.measure[|{ω | S.trajectory ω m = x}]
    let Y := markovPathShift m ∘ S.trajectory
    (∃ R : SourceMarkovProcess Ω E, R.measure = Q ∧ R.trajectory = Y ∧
      R.initialLaw = constructCmPointInitialLaw x ∧ R.transition = S.transition) ∧
    Indep (MeasurableSpace.comap Y MeasurableSpace.pi) (sourceMarkovProcessFiltration S m) Q := by
  dsimp only
  rw [markovPathShift_trajectory]
  have h := sourceMarkov_weakMarkov S m x hx
  exact ⟨h.2.1, h.2.2.2.1⟩

/-- At a stopping time T the future path agrees with θₘ(X) on each finite
fiber T=m. Under the finite-endpoint conditional it has the restarted chain
law and is independent of the stopped natural past. -/
theorem markovPathShift_strong (S : SourceMarkovProcess Ω E) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (sourceMarkovProcessFiltration S) T) (x : E)
    (hx : S.measure (finiteStoppingEndpoint S T x) ≠ 0) :
    ∃ R : SourceMarkovProcess Ω E,
      R.measure = S.measure[|finiteStoppingEndpoint S T x] ∧
      (∀ ω (m : ℕ), T ω = m → R.trajectory ω = markovPathShift m (S.trajectory ω)) ∧
      R.initialLaw = constructCmPointInitialLaw x ∧ R.transition = S.transition ∧
      Measure.map R.trajectory R.measure = (canonicalSourceLawFrom S.transition S.transition_row_sum x).measure ∧
      Indep (MeasurableSpace.comap R.trajectory MeasurableSpace.pi) hT.measurableSpace R.measure := by
  obtain ⟨Y, hYm, hY⟩ := finiteStoppingFuture_exists S T hT x
  obtain ⟨⟨R, hr, hq, hi, hp⟩, hLaw, hInd⟩ := strongMarkov_finiteEndpoint_chain S T hT x hx Y hYm hY
  refine ⟨R, hq, ?_, hi, hp, by rwa [hr, hq], by rwa [hr, hq]⟩
  intro ω m hm
  rw [hr, hY ω m hm]
  funext n
  exact (markovPathShift_apply m (S.trajectory ω) n).symm

end ProSto.Markov
