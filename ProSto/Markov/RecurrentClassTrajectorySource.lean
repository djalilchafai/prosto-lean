import ProSto.Markov.SourceRecurrentClassesClosed
import ProSto.Markov.RecurrentPositiveHitInfiniteVisitsSource

/-! Exact source atom ch-markov.tex:915–917. Starting from a recurrent state,
the actual chain returns infinitely often at positive times, never leaves
its recurrence class, and visits every class state infinitely often. All
conclusions hold together on one probability-one event. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- The full recurrent-class trajectory sentence on the actual canonical
chain. There is no irreducibility or assumed class-closedness premise. -/
theorem canonical_recurrentClass_trajectory_source
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w=1) (x : E)
    (hx : canonicalReturnProbability K hK x x=1) :
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      pathVisitCountAfterZero x ω=∞ ∧
      (∀ n : ℕ,ω n∈sourceCommunicationClass K x) ∧
      (∀ y∈sourceCommunicationClass K x,pathVisitCount y ω=∞) := by
  letI := (canonicalSourceLawFrom K hK x).probability
  have hvis (y : E) : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,
      y∈sourceCommunicationClass K x → pathVisitCount y ω=∞ := by
    by_cases hy : y∈sourceCommunicationClass K x
    · have hpos : 0<canonicalReturnProbability K hK x y := by
        change sourceKernelCommunicates K x y at hy
        rcases hy with heq|⟨hxy,hyx⟩
        · rw [← heq,hx]
          norm_num
        · exact (canonicalReturnProbability_pos_iff_leads K hK x y).mpr hxy
      have hp := canonical_recurrent_positiveHit_infiniteVisits_source K hK x y hx hpos
      have ha : ∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,pathVisitCount y ω=∞ := by
        rw [ae_iff]
        exact (prob_compl_eq_zero_iff (pathInfiniteVisitsSet_measurable y)).mpr hp
      filter_upwards [ha] with ω hω _
      exact hω
    · exact ae_of_all _ (fun _ h => (hy h).elim)
  have hstay := sourceRecurrentClass_stays_ae K hK x hx x (sourceKernelCommunicates_refl K x)
  filter_upwards [hstay,ae_all_iff.mpr hvis] with ω hs hv
  have hself := hv x (sourceKernelCommunicates_refl K x)
  exact ⟨(pathVisitCount_infinite_iff_afterZero x ω).mp hself,hs,hv⟩

/-- Literal original-space recurrent-class trajectory statement under P^x.
The sole recurrence input is probability one of the given process's actual
positive self-return event. Its trajectory law and class behavior are derived. -/
theorem sourceMarkov_recurrentClass_trajectory_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) (x : E)
    (hstart : S.initialLaw = fun z => if z=x then 1 else 0)
    (hx : sourceMarkovPositiveHitProbability S x=1) :
    ∀ᵐ ω ∂S.measure,
      pathVisitCountAfterZero x (S.trajectory ω)=∞ ∧
      (∀ n : ℕ,S.trajectory ω n∈sourceCommunicationClass S.transition x) ∧
      (∀ y∈sourceCommunicationClass S.transition x,pathVisitCount y (S.trajectory ω)=∞) := by
  have hp := sourceMarkov_positiveHit_probability S S.transition S.transition_row_sum
    x hstart rfl x
  have hc := canonical_recurrentClass_trajectory_source S.transition S.transition_row_sum x
    (by rwa [← hp])
  rw [← sourceMarkov_pointStart_pathLaw S S.transition S.transition_row_sum x hstart rfl] at hc
  exact ae_of_ae_map S.measurable_trajectory.aemeasurable hc

end ProSto.Markov
