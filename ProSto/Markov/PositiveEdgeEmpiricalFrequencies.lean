import ProSto.Markov.ObservedPositiveEdgeProcess

/-! Source `estimP`: actual invariant edge probability and applications of
the accepted original LGN to the original chain and the derived edge chain.
No empirical frequency or estimator limit is a premise. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem probabilityMeasure_atom_sum (μ : Measure E) (hprob : IsProbabilityMeasure μ) :
    ∑' y, μ {y} = 1 := by
  letI := hprob
  have hh := congrArg (fun ν : Measure E => ν Set.univ) (Measure.sum_smul_dirac μ)
  rw [Measure.sum_apply _ MeasurableSet.univ] at hh
  simpa only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] using hh

def positiveEdgeProbabilityMeasure (K : E → E → ℝ≥0∞) (π : E → ℝ≥0∞) : Measure (PositiveEdge K) :=
  Measure.sum fun a => positiveEdgeWeight K π a • Measure.dirac a

theorem positiveEdgeProbabilityMeasure_singleton (K : E → E → ℝ≥0∞) (π : E → ℝ≥0∞)
    (a : PositiveEdge K) :
    positiveEdgeProbabilityMeasure K π {a} = positiveEdgeWeight K π a :=
  Measure.sum_smul_dirac_singleton

theorem positiveEdgeProbabilityMeasure_probability (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1) (π : E → ℝ≥0∞) (hπ : ∑' x, π x = 1) :
    IsProbabilityMeasure (positiveEdgeProbabilityMeasure K π) := by
  constructor
  simpa [positiveEdgeProbabilityMeasure, Measure.sum_apply, Measure.smul_apply] using
    positiveEdgeWeight_sum K hK π hπ

theorem positiveEdgeProbabilityMeasure_invariant (K : E → E → ℝ≥0∞)
    (π : E → ℝ≥0∞) (hπ : InvariantENNWeight K π) :
    InvariantENNWeight (positiveEdgeKernel K) (fun a => positiveEdgeProbabilityMeasure K π {a}) := by
  simp only [positiveEdgeProbabilityMeasure_singleton]
  exact positiveEdgeWeight_invariant K π hπ

/-- Original LGN applied to the singleton indicator, retaining the original
pre-n time-zero occupation convention. -/
theorem sourceMarkov_probability_state_frequency (S : SourceMarkovProcess Ω E)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower S.transition n u v)
    (hrec : CanonicalKernelRecurrent S.transition S.transition_row_sum)
    (hpositive : ∀ x, canonicalMeanReturnTime S.transition S.transition_row_sum x < ⊤)
    (μ : Measure E) (hprob : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight S.transition (fun y => μ {y})) (x : E) :
    ∀ᵐ ω ∂S.measure,
      Tendsto (fun n => (singletonVisitCount x (S.trajectory ω) n : ℝ)/(n : ℝ)) atTop (𝓝 (μ {x}).toReal) := by
  letI := hprob
  let f : E → ℝ := ({x} : Set E).indicator (fun _ => 1)
  have hf : Integrable f μ := (integrable_const (1 : ℝ)).indicator (measurableSet_singleton x)
  have hh := (sourceMarkov_lgn_markov_full_source_theorem S hirr hrec).2.2
    hpositive μ hprob hInv f hf
  have hs : (∑' y, f y * (μ {y}).toReal) = (μ {x}).toReal := by
    rw [tsum_eq_single x]
    · simp [f]
    · intro y hy
      simp [f, Set.indicator, hy]
  have he (η : ℕ → E) (n : ℕ) : pathRewardSum f n η = (singletonVisitCount x η n : ℝ) := by
    unfold pathRewardSum singletonVisitCount
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : η i = x <;> simp [f, Set.indicator, h]
  simpa only [hs, he] using hh

/-- Accepted original LGN for the literal observed edge chain, with all of
its irreducibility, invariant probability and return hypotheses derived. -/
theorem sourceMarkov_positiveEdge_state_frequency (S : SourceMarkovProcess Ω E)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower S.transition n u v)
    (μ : Measure E) (hprob : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight S.transition (fun y => μ {y}))
    (default a : PositiveEdge S.transition) :
    ∀ᵐ ω ∂S.measure,
      Tendsto (fun n => (singletonVisitCount a (positiveEdgeTrajectory S default ω) n : ℝ)/(n : ℝ)) atTop
        (𝓝 ((μ {a.val.1}).toReal * (S.transition a.val.1 a.val.2).toReal)) := by
  let π : E → ℝ≥0∞ := fun y => μ {y}
  have hsum := probabilityMeasure_atom_sum μ hprob
  have hp := positiveEdgeKernel_positiveRecurrent S.transition S.transition_row_sum hirr π hInv hsum
  have hh := sourceMarkov_probability_state_frequency (sourceMarkov_positiveEdgeProcess S default)
    (positiveEdgeKernel_irreducible S.transition hirr) hp.1 hp.2
    (positiveEdgeProbabilityMeasure S.transition π)
    (positiveEdgeProbabilityMeasure_probability S.transition S.transition_row_sum π hsum)
    (positiveEdgeProbabilityMeasure_invariant S.transition π hInv) a
  simpa only [sourceMarkov_positiveEdgeProcess, positiveEdgeProbabilityMeasure_singleton,
    positiveEdgeWeight, π, ENNReal.toReal_mul] using hh

end ProSto.Markov
