import ProSto.Markov.CommunicationClassesFullSourceTheorem
import ProSto.Markov.CanonicalInitialRestrictionAndPowers
import ProSto.Markov.AbsorptionSourceFirstHit

/-! Source `rec-fini` clause (i): finite transient occupation on the original
sample space forces an actual recurrent-state entrance. No irreducibility or
initial-state law assumption is added. -/
open MeasureTheory Set Classical
open scoped ENNReal
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  [MeasurableSingletonClass E] [Countable E] [DecidableEq E]

/-- Tonelli identifies actual occupation on the original Ω with the initial
law weighted Green potential, derived from primitive source marginals. -/
theorem sourceMarkovProcess_lintegral_visits (S : SourceMarkovProcess Ω E) (y : E) :
    (∫⁻ ω,pathVisitCount y (S.trajectory ω) ∂S.measure)=
      ∑' x,S.initialLaw x*kernelGreenPotential S.transition x y := by
  have hm (n : ℕ) : Measurable (fun ω => if S.trajectory ω n=y then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite ((measurableSet_singleton y).preimage (sourceMarkovProcess_coordinate_measurable S n))
      measurable_const measurable_const
  unfold pathVisitCount
  rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
  have hterm (n : ℕ) : (∫⁻ ω,if S.trajectory ω n=y then (1 : ℝ≥0∞) else 0 ∂S.measure)=
      S.measure {ω | S.trajectory ω n=y} := by
    have he : (fun ω => if S.trajectory ω n=y then (1 : ℝ≥0∞) else 0)=
        {ω | S.trajectory ω n=y}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext ω
      simp [Set.indicator]
    have hEvent : MeasurableSet {ω | S.trajectory ω n=y} :=
      (measurableSet_singleton y).preimage (sourceMarkovProcess_coordinate_measurable S n)
    rw [he]
    change (∫⁻ ω,{ω | S.trajectory ω n=y}.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂S.measure)=_
    rw [lintegral_indicator hEvent]
    simp
  simp_rw [hterm,sourceMarkovProcess_marginal]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro x
  exact ENNReal.tsum_mul_left

/-- On finite E, each actual transient state has finite expected total visits
under every original initial law on every original measurable sample space. -/
theorem finite_source_transient_visit_integral_lt_top [Finite E]
    (S : SourceMarkovProcess Ω E) (y : E)
    (hy : sourceStateTransient S.transition S.transition_row_sum y) :
    (∫⁻ ω,pathVisitCount y (S.trajectory ω) ∂S.measure)<⊤ := by
  letI := Fintype.ofFinite E
  rw [sourceMarkovProcess_lintegral_visits,tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro x _
  have hν : S.initialLaw x<⊤ := ENNReal.lt_top_of_tsum_ne_top
    (by rw [S.initialLaw_sum]; exact ENNReal.one_ne_top) x
  exact ENNReal.mul_lt_top hν (lt_top_iff_ne_top.mpr
    (canonicalGreen_incoming_finite_of_returnProbability_lt_one S.transition S.transition_row_sum y hy x))

/-- Hence every transient state is visited finitely many times almost surely,
with no completion of the source sigma-algebra required. -/
theorem finite_source_transient_visits_ae [Finite E]
    (S : SourceMarkovProcess Ω E) :
    ∀ᵐ ω ∂S.measure,∀ y,sourceStateTransient S.transition S.transition_row_sum y →
      pathVisitCount y (S.trajectory ω)<⊤ := by
  apply ae_all_iff.mpr
  intro y
  by_cases hy : sourceStateTransient S.transition S.transition_row_sum y
  · have hm := (pathVisitCount_measurable y).comp S.measurable_trajectory
    filter_upwards [ae_lt_top hm (ne_of_lt (finite_source_transient_visit_integral_lt_top S y hy))] with ω hω _
    exact hω
  · exact ae_of_all _ (fun _ h => (hy h).elim)

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
/-- A finite-state infinite trajectory has infinite total occupation. This
pathwise counting identity is the source pigeonhole argument. -/
theorem finite_path_total_visits_eq_top [Finite E] (ω : ℕ → E) :
    (∑' y,pathVisitCount y ω)=⊤ := by
  unfold pathVisitCount
  rw [ENNReal.tsum_comm]
  simp

/-- The original process actually reaches a recurrent state almost surely. -/
theorem finite_source_recurrent_capture_ae [Finite E] (S : SourceMarkovProcess Ω E) :
    ∀ᵐ ω ∂S.measure,∃ n,sourceStateRecurrent S.transition S.transition_row_sum (S.trajectory ω n) := by
  letI := Fintype.ofFinite E
  filter_upwards [finite_source_transient_visits_ae S] with ω hω
  by_contra hnone
  have hall (y : E) : pathVisitCount y (S.trajectory ω)<⊤ := by
    by_cases hy : sourceStateTransient S.transition S.transition_row_sum y
    · exact hω y hy
    · have hrec : sourceStateRecurrent S.transition S.transition_row_sum y := by
        by_contra hr
        exact hy ((sourceStateTransient_iff_not_recurrent _ _ y).mpr hr)
      have hnever (n : ℕ) : S.trajectory ω n≠y := by
        intro hn
        exact hnone ⟨n,hn ▸ hrec⟩
      have hz : pathVisitCount y (S.trajectory ω)=0 := by simp [pathVisitCount,hnever]
      simp [hz]
  have hfinite : (∑' y,pathVisitCount y (S.trajectory ω))<⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr (fun y _ => hall y)
  rw [finite_path_total_visits_eq_top] at hfinite
  exact (lt_irrefl _ hfinite)

/-- The actual source first entrance T_ER is finite AE, including entrance at
zero. The conclusion uses its extended value, not a totalized natural time. -/
theorem finite_source_first_recurrent_hit_ae [Finite E] (S : SourceMarkovProcess Ω E) :
    ∀ᵐ ω ∂S.measure,sourcePathFirstHit
      {y | sourceStateRecurrent S.transition S.transition_row_sum y} (S.trajectory ω)<⊤ := by
  filter_upwards [finite_source_recurrent_capture_ae S] with ω hω
  apply lt_top_iff_ne_top.mpr
  intro ht
  exact ((sourcePathFirstHit_eq_top_iff _ _).mp ht) hω

/-- A source chain witnesses nonempty state space through its probability
law. Finite state space therefore has an actual recurrent state. -/
theorem finite_source_recurrent_nonempty [Finite E] (S : SourceMarkovProcess Ω E) :
    ∃ y,sourceStateRecurrent S.transition S.transition_row_sum y := by
  letI := S.probability
  obtain ⟨ω,n,hn⟩ := (finite_source_recurrent_capture_ae S).exists
  exact ⟨S.trajectory ω n,hn⟩

end ProSto.Markov
