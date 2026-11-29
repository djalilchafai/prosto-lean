import ProSto.Poisson.SourcePoissonNaturalPast
import ProSto.Poisson.SourcePoissonActualResidualIid

/-!
# Full original-source weak Markov theorem for the simple Poisson process

Source: `ch-poisson.tex:pps-markov-faible`, statement and random-prefix
memoryless proof. Every input is an original iid exponential waiting-time
hypothesis. Actual nonexplosion, count brackets, finite history, residual
clock, full shifted-process law and independence from the natural past are
derived. The conditional clause is given both unnormalized (all count
values, including null events) and normalized on nonnull count events.
-/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace ProSto.Poisson

/-- All literal clauses of `pps-markov-faible` from the original construction. -/
theorem pps_markov_faible_full_source
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    HasLaw (sourcePoissonIidPath E) (sourcePoissonProcessLaw rate) P ∧
    (∀ᵐ ω ∂P, (∀ i, 0 < E i ω) ∧
      (∀ x : ℝ, ∃ n, x < sourcePoissonArrival (fun i => E i ω) n) ∧
      sourcePoissonIidPath E ω 0 = 0 ∧
      Monotone (sourcePoissonIidPath E ω) ∧
      (∀ n, sourcePoissonCount (fun i => E i ω)
        (sourcePoissonArrival (fun i => E i ω) n) = n)) ∧
    (∀ s : ℝ≥0,
      HasLaw (sourcePoissonIidShift E s) (sourcePoissonProcessLaw rate) P ∧
      Indep (MeasurableSpace.comap (sourcePoissonIidShift E s) inferInstance)
        (sourcePoissonIidPastSigma E s) P ∧
      IndepFun (sourcePoissonIidShift E s) (fun ω => sourcePoissonIidPath E ω s) P ∧
      HasLaw (sourcePoissonIidResidual E s) (sourcePoissonWaitLaw rate) P ∧
      (sourcePoissonIidShift E s =ᵐ[P]
        fun ω => sourcePoissonPath (sourcePoissonIidResidual E s ω)) ∧
      IndepFun (sourcePoissonIidResidual E s) (sourcePoissonIidPast E s) P) ∧
    (∀ (s : ℝ≥0) (m : ℕ)
      (B : Set ({u : ℝ≥0 // u ≤ s} → ℕ)), MeasurableSet B →
      (P.restrict {ω | sourcePoissonIidPath E ω s = m ∧ sourcePoissonIidPast E s ω ∈ B}).map
        (sourcePoissonIidFuture E s) =
        P {ω | sourcePoissonIidPath E ω s = m ∧ sourcePoissonIidPast E s ω ∈ B} •
          sourcePoissonStartedLaw rate m) ∧
    (∀ (s : ℝ≥0) (m : ℕ), P {ω | sourcePoissonIidPath E ω s = m} ≠ 0 →
      HasLaw (sourcePoissonIidFuture E s) (sourcePoissonStartedLaw rate m)
        (cond P {ω | sourcePoissonIidPath E ω s = m}) ∧
      Indep (MeasurableSpace.comap (sourcePoissonIidFuture E s) inferInstance)
        (sourcePoissonIidPastSigma E s)
        (cond P {ω | sourcePoissonIidPath E ω s = m})) := by
  refine ⟨sourcePoisson_iid_path_law P E hE rate hr hlaw hind, ?_, ?_,
    sourcePoisson_iid_restricted_future_law P E hE rate hr hlaw hind, ?_⟩
  · filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
    refine ⟨hw.1, hw.2, sourcePoissonCount_zero _ hw.1 hw.2, ?_,
      sourcePoissonCount_at_arrival _ hw.1 hw.2⟩
    intro s t hst
    exact sourcePoissonCount_mono _ s t s.prop (by exact_mod_cast hst) hw.1 hw.2
  · intro s
    refine ⟨sourcePoisson_iid_shifted_law P E hE rate hr hlaw hind s,
      sourcePoisson_iid_shifted_independent_naturalPast P E hE rate hr hlaw hind s, ?_,
      sourcePoisson_iid_residual_law P E hE rate hr hlaw hind s,
      sourcePoisson_iid_shift_eq_actual_residual P E rate hr hlaw hind s,
      sourcePoisson_iid_residual_independent_past P E hE rate hr hlaw hind s⟩
    exact (sourcePoisson_iid_shifted_independent_past P E hE rate hr hlaw hind s).comp
      measurable_id (measurable_pi_apply (⟨s, le_rfl⟩ : {u : ℝ≥0 // u ≤ s}))
  · intro s m hm
    have h := sourcePoisson_iid_conditioned_future P E hE rate hr hlaw hind s m hm
    refine ⟨h.1, ?_⟩
    rw [sourcePoissonIidPastSigma_eq]
    exact (IndepFun_iff_Indep _ _ _).mp h.2

end ProSto.Poisson
