import ProSto.Poisson.SourcePoissonConditionalPast

/-! Literal conditional PPS(m,rate) assertion in `pps-markov-faible`, for the
actual original iid exponential construction and its full natural past. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace ProSto.Poisson

def sourcePoissonAddStart (m : ℕ) (p : ℝ≥0 → ℕ) : ℝ≥0 → ℕ := fun t => m + p t

def sourcePoissonStartedLaw (rate : ℝ) (m : ℕ) : Measure (ℝ≥0 → ℕ) :=
  (sourcePoissonProcessLaw rate).map (sourcePoissonAddStart m)

def sourcePoissonIidFuture {Ω : Type*} (E : ℕ → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ≥0 → ℕ :=
  fun t => sourcePoissonIidPath E ω (s+t)

theorem measurable_sourcePoissonAddStart (m : ℕ) : Measurable (sourcePoissonAddStart m) := by
  apply measurable_pi_iff.mpr
  intro t
  exact measurable_const.add (measurable_pi_apply t)

/-- The future path under the actual count event is the shifted path started at m. -/
theorem sourcePoisson_iid_future_on_count
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (s : ℝ≥0) (m : ℕ) :
    sourcePoissonIidFuture E s =ᵐ[P.restrict {ω | sourcePoissonIidPath E ω s = m}]
      (fun ω => sourcePoissonAddStart m (sourcePoissonIidShift E s ω)) := by
  have hm : Measurable (fun ω => sourcePoissonIidPath E ω s) :=
    (measurable_sourcePoissonCount s).comp (measurable_pi_iff.mpr hE)
  filter_upwards [ae_restrict_of_ae (sourcePoisson_clock_good_ae P E rate hr hlaw hind),
    ae_restrict_mem ((measurableSet_singleton m).preimage hm)] with ω hw hcount
  funext t
  have hc : sourcePoissonCount (fun i => E i ω) s = m := hcount
  have hle := sourcePoissonCount_mono (fun i => E i ω) s (s+t) s.prop
    (by exact_mod_cast le_add_of_nonneg_right t.prop) hw.1 hw.2
  change sourcePoissonCount (fun i => E i ω) (s+t) =
    m + (sourcePoissonCount (fun i => E i ω) (s+t) - sourcePoissonCount (fun i => E i ω) s)
  rw [hc] at hle ⊢
  exact (Nat.add_sub_of_le hle).symm

/-- Conditional full future path law and independence, on every nonnull
count event. Null events are handled by the unnormalized identity separately. -/
theorem sourcePoisson_iid_conditioned_future
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (s : ℝ≥0) (m : ℕ) (hpos : P {ω | sourcePoissonIidPath E ω s = m} ≠ 0) :
    HasLaw (sourcePoissonIidFuture E s) (sourcePoissonStartedLaw rate m)
      (cond P {ω | sourcePoissonIidPath E ω s = m}) ∧
    IndepFun (sourcePoissonIidFuture E s) (sourcePoissonIidPast E s)
      (cond P {ω | sourcePoissonIidPath E ω s = m}) := by
  let H : Set ({u : ℝ≥0 // u ≤ s} → ℕ) := {p | p ⟨s, le_rfl⟩ = m}
  have hH : MeasurableSet H := (measurableSet_singleton m).preimage (measurable_pi_apply _)
  have hseq := measurable_pi_iff.mpr hE
  have hf : Measurable (sourcePoissonIidShift E s) :=
    (measurable_sourcePoissonShiftedPath s).comp hseq
  have hg : Measurable (sourcePoissonIidPast E s) :=
    (measurable_sourcePoissonPast s).comp hseq
  have hi := sourcePoisson_iid_shifted_independent_past P E hE rate hr hlaw hind s
  have he : sourcePoissonIidPast E s ⁻¹' H = {ω | sourcePoissonIidPath E ω s = m} := rfl
  have hmap := sourcePoisson_independent_conditional_law P _ _ hf hg hi H hH (by simpa only [he] using hpos)
  rw [he] at hmap
  have hshift : HasLaw (sourcePoissonIidShift E s) (sourcePoissonProcessLaw rate)
      (cond P {ω | sourcePoissonIidPath E ω s = m}) :=
    ⟨hf.aemeasurable, hmap.trans (sourcePoisson_iid_shifted_law P E hE rate hr hlaw hind s).map_eq⟩
  have hstart : HasLaw (sourcePoissonAddStart m) (sourcePoissonStartedLaw rate m)
      (sourcePoissonProcessLaw rate) := ⟨(measurable_sourcePoissonAddStart m).aemeasurable, rfl⟩
  have hae : sourcePoissonIidFuture E s =ᵐ[cond P {ω | sourcePoissonIidPath E ω s = m}]
      (fun ω => sourcePoissonAddStart m (sourcePoissonIidShift E s ω)) :=
    Measure.ae_smul_measure (sourcePoisson_iid_future_on_count P E hE rate hr hlaw hind s m) _
  constructor
  · exact (hstart.fun_comp hshift).congr hae
  · have hcond := sourcePoisson_independent_conditional_past P _ _ hf hg hi H hH
      (by simpa only [he] using hpos)
    rw [he] at hcond
    exact (hcond.comp (measurable_sourcePoissonAddStart m) measurable_id).congr hae.symm
      (Filter.Eventually.of_forall (fun _ => rfl))

end ProSto.Poisson
