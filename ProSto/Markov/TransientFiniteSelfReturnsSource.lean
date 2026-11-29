import ProSto.Markov.CanonicalGeometricVisitLaw
import ProSto.Markov.SourceMarkovGHOriginalSpace

/-! Refined first assertion of ch-markov.tex:918–919: starting at a transient
state, only finitely many strictly-positive self-returns occur almost surely.
The actual set of return times is finite; no totalized natural count is used
to assert finiteness. Capture and visits to other transient states are outside
this isolated child of the composite sentence at lines918–921. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

private theorem finite_positiveReturnTimes_of_afterZero_ne_top
    {E : Type*} [DecidableEq E] (x : E) (ω : ℕ → E)
    (h : pathVisitCountAfterZero x ω≠∞) :
    {n : ℕ | 0<n ∧ ω n=x}.Finite := by
  classical
  let A : Set ℕ := {n | ω n=x}
  have htotal : pathVisitCount x ω≠∞ := fun ht =>
    h ((pathVisitCount_infinite_iff_afterZero x ω).mp ht)
  have hcard : pathVisitCount x ω=A.encard := by
    change (∑' n : ℕ,if ω n=x then (1:ℝ≥0∞) else 0)=_
    have he : (fun n : ℕ => if ω n=x then (1:ℝ≥0∞) else 0)=
        A.indicator (fun _ => (1:ℝ≥0∞)) := by
      funext n
      simp [A,Set.indicator]
    rw [he,← tsum_subtype A (fun _ : ℕ => (1:ℝ≥0∞)),ENNReal.tsum_set_one]
  have hfinite : A.Finite := by
    by_contra hf
    have hi : A.Infinite := hf
    apply htotal
    rw [hcard,hi.encard_eq]
    simp
  exact hfinite.subset (fun n hn => hn.2)

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- Exact finite-self-return child on the actual canonical source chain.
Only the stochastic rows and actual positive-return transience are inputs. -/
theorem canonical_transient_finiteSelfReturns_source
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w=1) (x : E)
    (hx : canonicalReturnProbability K hK x x<1) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      {n : ℕ | 0<n ∧ ω n=x}.Finite ∧ pathVisitCountAfterZero x ω<∞ := by
  filter_upwards [canonical_afterZero_finite_ae K hK x hx] with ω hω
  exact ⟨finite_positiveReturnTimes_of_afterZero_ne_top x ω hω,lt_top_iff_ne_top.mpr hω⟩

/-- On the original arbitrary sample space under P^x, actual transience of
its positive self-return event implies AE finiteness of actual return times
and actual positive-time occupation. No first-hit or path-law contract input. -/
theorem sourceMarkov_transient_finiteSelfReturns_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) (x : E)
    (hstart : S.initialLaw = fun z => if z=x then 1 else 0)
    (hx : sourceMarkovPositiveHitProbability S x<1) :
    ∀ᵐ ω ∂S.measure,
      {n : ℕ | 0<n ∧ S.trajectory ω n=x}.Finite ∧
      pathVisitCountAfterZero x (S.trajectory ω)<∞ := by
  have hp := sourceMarkov_positiveHit_probability S S.transition S.transition_row_sum
    x hstart rfl x
  have hc := canonical_transient_finiteSelfReturns_source S.transition S.transition_row_sum x
    (by rwa [← hp])
  rw [← sourceMarkov_pointStart_pathLaw S S.transition S.transition_row_sum x hstart rfl] at hc
  exact ae_of_ae_map S.measurable_trajectory.aemeasurable hc

end ProSto.Markov
