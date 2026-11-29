import ProSto.Markov.ClosedSetAbsorbingSource
import ProSto.Markov.FiniteSetTraceStoppedHistory
import ProSto.Markov.SourceFirstPassageAndReturn
import ProSto.Markov.NaturalPositivePaths

/-! Closed subsets and absorbing states in `ch-markov.tex` lines 858–861. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

variable {E Ω : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

omit [DecidableEq E] in
/-- Closedness expressed using the actual extended first entrance time to
the complement, with time one as the first eligible observation. -/
theorem closedSet_iff_positiveExit (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (F : Set E) :
    sourceKernelClassClosed K hK F ↔ ∀ x ∈ F,
      (canonicalSourceLawFrom K hK x).measure {w | actualPositiveSetHitTime Fᶜ w < ⊤} = 0 := by
  have ht (w : ℕ → E) : sourcePositiveSetHit Fᶜ w = actualPositiveSetHitTime Fᶜ w := by
    classical
    by_cases h : ∃ n : ℕ, 0 < n ∧ w n ∉ F <;>
      simp [sourcePositiveSetHit, actualPositiveSetHitTime, actualFirstPositiveSetHit, h]
  simp only [sourceKernelClassClosed, ht]

/-- The positive-exit condition is equivalent to absence of a single-step
transition of positive mass from a member of F to a state outside F. -/
theorem closedSet_iff_no_exit_edge (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (F : Set E) :
    sourceKernelClassClosed K hK F ↔ ∀ x ∈ F, ∀ y ∉ F, K x y = 0 := by
  constructor
  · intro hc x hx y hy
    have hnull : (canonicalSourceLawFrom K hK x).measure {w | w 1 = y} = 0 := by
      apply measure_mono_null _ (hc x hx)
      intro w hw
      exact (sourcePositiveSetHit_lt_top_iff _ _).2 ⟨1, by decide, (show w 1 = y from hw) ▸ hy⟩
    simpa only [canonicalSourceLawFrom_marginal, countableKernelPower_one] using hnull
  · intro hedge
    apply (sourceClosedSet_iff_canonical_absorbing_source K hK F).2
    intro x hx
    let P := (canonicalSourceLawFrom K hK x).measure
    let : IsProbabilityMeasure P := (canonicalSourceLawFrom K hK x).probability
    have hinit : ∀ᵐ w ∂P, w 0 = x := by
      apply (prob_compl_eq_zero_iff ((measurableSet_singleton x).preimage (measurable_pi_apply 0))).2
      change P {w | w 0 = x} = 1
      simpa [P, countableKernelPower] using canonicalSourceLawFrom_marginal K hK x 0 x
    have hp : ∀ᵐ w ∂P, ∀ n, 0 < K (w n) (w (n+1)) :=
      sourceMarkovProcess_estimP_positive_edges_ae (finiteSetCanonicalSourceProcess K hK x)
    filter_upwards [hinit, hp] with w hw hpath n
    induction n with
    | zero => exact hw ▸ hx
    | succ n ih =>
      by_contra hout
      exact (hpath n).ne' (hedge (w n) ih (w (n+1)) hout)

/-- A state is absorbing precisely when its transition row puts mass one
on itself. -/
theorem absorbingState_iff_diagonal_one (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E) :
    sourceKernelClassClosed K hK {x} ↔ K x x = 1 := by
  constructor
  · intro hc
    have h := (closedSet_iff_no_exit_edge K hK {x}).1 hc x (Set.mem_singleton x)
    rw [← hK x, tsum_eq_single x (fun y hy => h y (by simpa using hy))]
  · intro hxx
    apply (closedSet_iff_no_exit_edge K hK {x}).2
    intro z hz y hy
    have hzx : z = x := hz
    subst z
    let P := (canonicalSourceLawFrom K hK x).measure
    let : IsProbabilityMeasure P := (canonicalSourceLawFrom K hK x).probability
    have hm : MeasurableSet {w : ℕ → E | w 1 = x} := (measurableSet_singleton x).preimage (measurable_pi_apply 1)
    have hmass : P {w | w 1 = x} = 1 := by
      rw [show P {w | w 1 = x} = K x x from (canonicalSourceLawFrom_marginal K hK x 1 x).trans (countableKernelPower_one _ _ _), hxx]
    have hn : P {w | w 1 = y} = 0 := by
      apply measure_mono_null _ ((prob_compl_eq_zero_iff hm).2 hmass)
      intro w hw he
      exact hy ((show w 1 = y from hw).symm.trans he)
    simpa only [P, canonicalSourceLawFrom_marginal, countableKernelPower_one] using hn

/-- On an original realization, a chain that enters a closed set stays
there almost surely. The diagonal-one test specializes this to a fixed state. -/
theorem source_closedSet_and_absorbingState_paths [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) :
    (∀ F : Set E, sourceKernelClassClosed S.transition S.transition_row_sum F →
      ∀ᵐ ω ∂S.measure, ∀ n m : ℕ, S.trajectory ω n ∈ F → S.trajectory ω (n+m) ∈ F) ∧
    (∀ x, S.transition x x = 1 →
      ∀ᵐ ω ∂S.measure, ∀ n m : ℕ, S.trajectory ω n = x → S.trajectory ω (n+m) = x) := by
  refine ⟨sourceMarkov_closedSet_absorbing_source S, ?_⟩
  intro x h
  exact sourceMarkov_closedSet_absorbing_source S {x} ((absorbingState_iff_diagonal_one _ _ x).2 h)

end ProSto.Markov
