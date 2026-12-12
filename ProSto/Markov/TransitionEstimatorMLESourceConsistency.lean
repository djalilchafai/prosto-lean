import ProSto.Markov.TransitionEstimatorMLERawCounterexample
import ProSto.Markov.TransitionEstimatorMLELikelihood

/-! The explicitly completed MLE agrees with the printed estimator on visited
rows and retains its source almost-sure consistency. This leaves the accepted
literal-ratio theorem unchanged. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem transitionMLEPairCount_cast_eq_source (η : ℕ → E) (n : ℕ) (x y : E) :
    (transitionMLEPairCount η n x y : ℝ) = pathTransitionPairCount x y η n := by
  rw [transitionMLEPairCount, transitionMLERowIndices, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_filter, Nat.cast_sum]
  unfold pathTransitionPairCount
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hx : η k = x <;> by_cases hy : η (k+1) = y <;>
    simp [hx,hy,Prod.mk.injEq]

theorem transitionMLE_completed_eq_source_on_visited (η : ℕ → E) (n : ℕ) (x y : E)
    (hn : transitionMLERowCount η n x ≠ 0) :
    (transitionMLECompletedKernel η n x y).toReal = transitionKernelEstimator x y η n := by
  rw [transitionMLECompletedKernel, ite_eq_right hn, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast, transitionMLEPairCount_cast_eq_source,
    transitionMLERowCount_eq_source, transitionKernelEstimator]

theorem transitionMLE_completed_source_consistency
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower S.transition n u v)
    (hpositive : ∀ x, canonicalMeanReturnTime S.transition S.transition_row_sum x < ⊤)
    (μ : Measure E) (hprob : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight S.transition (fun y => μ {y})) :
    ∀ᵐ ω ∂S.measure, ∀ x y,
      Tendsto (fun n => (transitionMLECompletedKernel (S.trajectory ω) n x y).toReal)
        atTop (𝓝 (S.transition x y).toReal) := by
  have hrec : CanonicalKernelRecurrent S.transition S.transition_row_sum :=
    fun x => canonical_recurrentAt_of_meanReturnTime_lt_top S.transition S.transition_row_sum x (hpositive x)
  have hsum := probabilityMeasure_atom_sum μ hprob
  have hmass (x : E) : 0 < (μ {x}).toReal := by
    have hp := invariantENNWeight_pos_of_irreducible S.transition (fun y => μ {y}) hInv
      (probabilityENNWeight_finite_nonzero (fun y => μ {y}) hsum).2 hirr x
    exact ENNReal.toReal_pos hp.ne' (measure_ne_top μ {x})
  have hvisited (x : E) : ∀ᵐ ω ∂S.measure, ∀ᶠ n in atTop,
      transitionMLERowCount (S.trajectory ω) n x ≠ 0 := by
    filter_upwards [sourceMarkov_probability_state_frequency S hirr hrec hpositive μ hprob hInv x]
      with ω hω
    have he := hω.eventually (lt_mem_nhds (hmass x))
    filter_upwards [he] with n hn
    intro hz
    rw [transitionMLERowCount_eq_source] at hz
    rw [hz, Nat.cast_zero, zero_div] at hn
    exact lt_irrefl _ hn
  filter_upwards [ae_all_iff.mpr hvisited,
    sourceMarkov_estimP_full_source_theorem S hirr hpositive μ hprob hInv] with ω hv he
  intro x y
  apply (he x y).1.congr'
  filter_upwards [hv x] with n hn
  exact (transitionMLE_completed_eq_source_on_visited (S.trajectory ω) n x y hn).symm

end ProSto.Markov
