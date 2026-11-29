import ProSto.Markov.PositiveEdgeEmpiricalFrequencies

/-! Source `estimP`: empirical edge counts are the actual observed edge
occupation counts; apply both original LGNs and divide their positive limit.
The zero-transition branch uses the proved null actual edge events. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

def pathTransitionPairCount (x y : E) (η : ℕ → E) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, if (η k, η (k+1))=(x,y) then 1 else 0

def transitionKernelEstimator (x y : E) (η : ℕ → E) (n : ℕ) : ℝ :=
  pathTransitionPairCount x y η n / (singletonVisitCount x η n : ℝ)

/-- The original numerator is exactly the derived edge-chain occupation. -/
theorem positiveEdge_visitCount_eq_actualPair_ae (S : SourceMarkovProcess Ω E)
    (default a : PositiveEdge S.transition) :
    ∀ᵐ ω ∂S.measure, ∀ n,
      (singletonVisitCount a (positiveEdgeTrajectory S default ω) n : ℝ) =
        pathTransitionPairCount a.val.1 a.val.2 (S.trajectory ω) n := by
  filter_upwards [positiveEdgeTrajectory_eq_actual_ae S default] with ω hω n
  unfold singletonVisitCount pathTransitionPairCount
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have he : positiveEdgeTrajectory S default ω k=a ↔
      (S.trajectory ω k, S.trajectory ω (k+1))=(a.val.1,a.val.2) := by
    constructor
    · intro h
      have hh := congrArg Subtype.val h
      rw [hω k] at hh
      exact hh
    · intro h
      apply Subtype.ext
      rw [hω k]
      exact h
  by_cases h : positiveEdgeTrajectory S default ω k=a
  · simp [h, he.mp h]
  · have hn := fun hp => h (he.mpr hp)
    have hn' : (S.trajectory ω k, S.trajectory ω (k+1)) ≠ a.val := by
      intro hp
      apply hn
      simpa using hp
    simp [h, hn']

/-- The accepted original LGN for X' yields the literal numerator frequency. -/
theorem sourceMarkov_positive_pair_frequency (S : SourceMarkovProcess Ω E)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower S.transition n u v)
    (μ : Measure E) (hprob : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight S.transition (fun y => μ {y})) (x y : E)
    (hxy : 0<S.transition x y) :
    ∀ᵐ ω ∂S.measure,
      Tendsto (fun n => pathTransitionPairCount x y (S.trajectory ω) n/(n : ℝ)) atTop
        (𝓝 ((μ {x}).toReal * (S.transition x y).toReal)) := by
  let a : PositiveEdge S.transition := ⟨(x,y),hxy⟩
  have hh := sourceMarkov_positiveEdge_state_frequency S hirr μ hprob hInv a a
  filter_upwards [hh, positiveEdge_visitCount_eq_actualPair_ae S a a] with ω hω he
  simpa only [he] using hω

/-- Exact zero-transition conclusion at every finite horizon, almost surely. -/
theorem sourceMarkov_zero_transitionEstimator_ae (S : SourceMarkovProcess Ω E) (x y : E)
    (hzero : S.transition x y=0) :
    ∀ᵐ ω ∂S.measure, ∀ n, transitionKernelEstimator x y (S.trajectory ω) n=0 := by
  filter_upwards [sourceMarkovProcess_estimP_positive_edges_ae S] with ω hω n
  have hn (k : ℕ) : (S.trajectory ω k, S.trajectory ω (k+1))≠(x,y) := by
    intro he
    have hp := hω k
    have hx : S.trajectory ω k=x := congrArg Prod.fst he
    have hy : S.trajectory ω (k+1)=y := congrArg Prod.snd he
    rw [hx, hy, hzero] at hp
    exact (lt_irrefl _ hp)
  simp [transitionKernelEstimator, pathTransitionPairCount, hn]

/-- The printed two-LGN quotient proof for positive transitions. -/
theorem sourceMarkov_positive_transitionEstimator_tendsto (S : SourceMarkovProcess Ω E)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower S.transition n u v)
    (hpositive : ∀ x, canonicalMeanReturnTime S.transition S.transition_row_sum x < ⊤)
    (μ : Measure E) (hprob : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight S.transition (fun y => μ {y})) (x y : E)
    (hxy : 0<S.transition x y) :
    ∀ᵐ ω ∂S.measure,
      Tendsto (transitionKernelEstimator x y (S.trajectory ω)) atTop (𝓝 (S.transition x y).toReal) := by
  letI := hprob
  have hrec : CanonicalKernelRecurrent S.transition S.transition_row_sum :=
    fun z => canonical_recurrentAt_of_meanReturnTime_lt_top S.transition S.transition_row_sum z (hpositive z)
  have hsum := probabilityMeasure_atom_sum μ hprob
  have hpos := invariantENNWeight_pos_of_irreducible S.transition (fun z => μ {z}) hInv
    (probabilityENNWeight_finite_nonzero (fun z => μ {z}) hsum).2 hirr x
  have hx : (μ {x}).toReal ≠ 0 := (ENNReal.toReal_pos hpos.ne' (measure_ne_top μ {x})).ne'
  have hnum := sourceMarkov_positive_pair_frequency S hirr μ hprob hInv x y hxy
  have hden := sourceMarkov_probability_state_frequency S hirr hrec hpositive μ hprob hInv x
  filter_upwards [hnum, hden] with ω hn hd
  have hh := hn.div hd hx
  have he : (fun n => (pathTransitionPairCount x y (S.trajectory ω) n/(n : ℝ)) /
      ((singletonVisitCount x (S.trajectory ω) n : ℝ)/(n : ℝ))) =ᶠ[atTop]
      transitionKernelEstimator x y (S.trajectory ω) := by
    filter_upwards [eventually_gt_atTop 0] with n hposn
    apply real_normalized_ratio_cancel
    exact_mod_cast hposn.ne'
  have hlimit : ((μ {x}).toReal * (S.transition x y).toReal)/(μ {x}).toReal = (S.transition x y).toReal := by
    field_simp
  simpa only [hlimit] using hh.congr' he

end ProSto.Markov
