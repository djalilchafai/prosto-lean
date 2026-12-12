import ProSto.Markov.IndependentMeetingGeometricTail
import ProSto.Markov.KernelLawMeasureCompositionContraction

/-! The actual independent-copy coupling turns the point-hitting estimate
into the printed geometric TV bound, without permanent coalescence. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem sourceKernelLawMeasure_uniform_geometric_bound (K : E → E → ℝ≥0∞)
    (hK : ∀ x,∑' y,K x y=1) (ε : ℝ≥0∞) (hε : ∀ x y,ε≤K x y)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ) (hInv : InvariantENNWeight K (fun x => μ {x}))
    (ν : Measure E) (hν : IsProbabilityMeasure ν) (z : E) (n : ℕ) :
    ProSto.Appendices.sourceTotalVariation (sourceKernelLawMeasure K ν n) μ≤((1-ε^2)^n).toReal := by
  let S := sourceMarkovProcess_from_initial_kernel (fun x => ν {x}) (probabilityMeasure_atom_sum ν hν) K hK
  let R := sourceMarkovProcess_from_initial_kernel (fun x => μ {x}) (probabilityMeasure_atom_sum μ hμ) K hK
  have hRS : R.transition = S.transition :=
    (show R.transition = K from rfl).trans (show S.transition = K from rfl).symm
  have hs := sourceMarkov_timeLaw_eq_kernelLawMeasure S ν (fun _ => rfl) n
  have hr := sourceMarkov_timeLaw_eq_kernelLawMeasure R μ (fun _ => rfl) n
  change Measure.map (fun ω => S.trajectory ω n) S.measure=sourceKernelLawMeasure K ν n at hs
  change Measure.map (fun ω => R.trajectory ω n) R.measure=sourceKernelLawMeasure K μ n at hr
  rw [sourceKernelLawMeasure_invariant K μ hInv n] at hr
  have ht := independentMeeting_totalVariation_bound S R hRS n
  rw [hs,hr] at ht
  have hg := independentMeeting_geometric_tail_bound S R hRS z ε hε n
  have hb : (1-ε^2)^n≠⊤ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    exact pow_le_one₀ bot_le tsub_le_self
  exact ht.trans (ENNReal.toReal_mono hb hg)

end ProSto.Markov
