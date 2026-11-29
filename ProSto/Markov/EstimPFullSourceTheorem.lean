import ProSto.Markov.TransitionKernelEstimatorLimits

/-! Full original `estimP`, ch-markov.tex:2841–2866. The literal empirical
pair/occupation ratio converges for every pair on one probability-one event,
with the original arbitrary initial law and original sample space. The proof
uses the actual positive-edge chain and both accepted original LGNs. -/
open MeasureTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- The empty observation horizon has no visits or edges; real division
assigns zero to the resulting estimator, without affecting the source limit. -/
@[simp] theorem transitionKernelEstimator_zero (x y : E) (η : ℕ → E) :
    transitionKernelEstimator x y η 0=0 := by
  simp [transitionKernelEstimator, pathTransitionPairCount, singletonVisitCount]

/-- Full original kernel-estimation theorem, including the literal zero-entry
branch and simultaneous almost-sure convergence for all countably many pairs.
Only the original primitive source chain, irreducibility, positive recurrence
and invariant probability law are premises. -/
theorem sourceMarkov_estimP_full_source_theorem (S : SourceMarkovProcess Ω E)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower S.transition n u v)
    (hpositive : ∀ x, canonicalMeanReturnTime S.transition S.transition_row_sum x < ⊤)
    (μ : Measure E) (hprob : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight S.transition (fun y => μ {y})) :
    ∀ᵐ ω ∂S.measure, ∀ x y : E,
      Tendsto (transitionKernelEstimator x y (S.trajectory ω)) atTop (𝓝 (S.transition x y).toReal) ∧
      (S.transition x y=0 → ∀ n, transitionKernelEstimator x y (S.trajectory ω) n=0) := by
  apply ae_all_iff.mpr
  intro x
  apply ae_all_iff.mpr
  intro y
  by_cases hz : S.transition x y=0
  · filter_upwards [sourceMarkov_zero_transitionEstimator_ae S x y hz] with ω hω
    refine ⟨?_, fun _ => hω⟩
    have he : transitionKernelEstimator x y (S.trajectory ω) = fun _ => 0 := funext hω
    rw [he, hz, ENNReal.toReal_zero]
    exact tendsto_const_nhds
  · have hxy : 0<S.transition x y := pos_iff_ne_zero.mpr hz
    filter_upwards [sourceMarkov_positive_transitionEstimator_tendsto S hirr hpositive μ hprob hInv x y hxy] with ω hω
    exact ⟨hω, fun h => (hz h).elim⟩

end ProSto.Markov
