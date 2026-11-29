import ProSto.Markov.SourceRecurrentReachability
import ProSto.Markov.SourceWeakMarkovComplete
import ProSto.Poisson.NonExplosionRecurrentStart

/-! The source recurrence argument for an arbitrary original chain whose
initial distribution charges no transient state. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [Countable S] [MeasurableSingletonClass S]
local instance : DecidableEq S := Classical.decEq S

theorem sourceCtmc_initial_restricted_path_law (C : SourceMarkovProcess Ω S) (x : S) :
    (C.measure.restrict {ω | C.trajectory ω 0=x}).map C.trajectory =
      C.measure {ω | C.trajectory ω 0=x} •
        (canonicalSourceLawFrom C.transition C.transition_row_sum x).measure := by
  have h := sourceMarkov_unnormalized_stopped_image C (fun _ => ((0 : ℕ) : WithTop ℕ))
    (isStoppingTime_const (sourceMarkovProcessFiltration C) 0) x Set.univ MeasurableSet.univ
  change Measure.map (sourceMarkovStoppedShift C (fun _ => ((0 : ℕ) : WithTop ℕ)) x)
    (C.measure.restrict (sourceMarkovEndpointEvent C (fun _ => ((0 : ℕ) : WithTop ℕ)) x)) =
    C.measure (sourceMarkovEndpointEvent C (fun _ => ((0 : ℕ) : WithTop ℕ)) x) • _ at h
  rw [sourceMarkovEndpointEvent_const, sourceMarkovStoppedShift_const] at h
  have hz : sourceMarkovTimeShift C 0 = C.trajectory := by
    funext ω n
    simp only [sourceMarkovTimeShift, Nat.zero_add]
  rwa [hz] at h

theorem sourceCtmc_recurrent_initial_infinite_visits (C : SourceMarkovProcess Ω S)
    (hrec : ∀ x, C.initialLaw x ≠ 0 → sourceStateRecurrent C.transition C.transition_row_sum x) :
    ∀ᵐ ω ∂C.measure, C.trajectory ω ∈ pathInfiniteVisitsSet (C.trajectory ω 0) := by
  have hx (x : S) : ∀ᵐ ω ∂C.measure,
      C.trajectory ω 0=x → C.trajectory ω ∈ pathInfiniteVisitsSet x := by
    have hm : MeasurableSet {ω | C.trajectory ω 0=x} :=
      (measurableSet_singleton x).preimage ((measurable_pi_apply 0).comp C.measurable_trajectory)
    by_cases hp : C.initialLaw x=0
    · have hz : C.measure {ω | C.trajectory ω 0=x}=0 := (C.initial_atom x).trans hp
      have hn : ∀ᵐ ω ∂C.measure, C.trajectory ω 0 ≠ x := by
        simpa only [ae_iff, not_not] using hz
      filter_upwards [hn] with ω hω
      exact fun he => False.elim (hω he)
    · have hv := sourceStateRecurrent_infiniteVisits_ae C.transition C.transition_row_sum x (hrec x hp)
      have hz : (C.measure.restrict {ω | C.trajectory ω 0=x}).map C.trajectory
          (pathInfiniteVisitsSet x)ᶜ=0 := by
        rw [sourceCtmc_initial_restricted_path_law, Measure.smul_apply]
        have hv0 : (canonicalSourceLawFrom C.transition C.transition_row_sum x).measure
            (pathInfiniteVisitsSet x)ᶜ=0 := ae_iff.mp hv
        rw [hv0, smul_zero]
      rw [Measure.map_apply C.measurable_trajectory (pathInfiniteVisitsSet_measurable x).compl] at hz
      have hv' : ∀ᵐ ω ∂C.measure.restrict {ω | C.trajectory ω 0=x},
          C.trajectory ω ∈ pathInfiniteVisitsSet x := ae_iff.mpr hz
      exact (ae_restrict_iff' hm).mp hv'
  filter_upwards [ae_all_iff.mpr hx] with ω hω
  exact hω (C.trajectory ω 0) rfl

theorem sourceCtmc_recurrent_initial_reciprocal_divergence (C : SourceMarkovProcess Ω S)
    (hrec : ∀ x, C.initialLaw x ≠ 0 → sourceStateRecurrent C.transition C.transition_row_sum x)
    (rate : S → ℝ) (hr : ∀ s, 0 < rate s) :
    ∀ᵐ ω ∂C.measure, ¬ Summable (fun k => 1 / rate (C.trajectory ω k)) := by
  classical
  filter_upwards [sourceCtmc_recurrent_initial_infinite_visits C hrec] with ω hω
  simpa only [one_div] using reciprocal_rates_not_summable_of_infinite_visits rate
    (C.trajectory ω) (C.trajectory ω 0) (hr _)
    (infiniteVisitSet_of_pathInfiniteVisits _ _ hω)

end ProSto.Poisson
