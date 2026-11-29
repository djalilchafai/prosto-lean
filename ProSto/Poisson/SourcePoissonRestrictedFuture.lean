import ProSto.Poisson.SourcePoissonConditionedFuture

/-! The conditional future assertion in unnormalized form, valid for every
count m and every past event even when the conditioning event is null. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace ProSto.Poisson

theorem sourcePoisson_iid_restricted_future_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i))
    (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (s : ℝ≥0) (m : ℕ)
    (B : Set ({u : ℝ≥0 // u ≤ s} → ℕ)) (hB : MeasurableSet B) :
    (P.restrict {ω | sourcePoissonIidPath E ω s = m ∧ sourcePoissonIidPast E s ω ∈ B}).map
      (sourcePoissonIidFuture E s) =
      P {ω | sourcePoissonIidPath E ω s = m ∧ sourcePoissonIidPast E s ω ∈ B} •
        sourcePoissonStartedLaw rate m := by
  let A : Set Ω := {ω | sourcePoissonIidPath E ω s = m ∧ sourcePoissonIidPast E s ω ∈ B}
  let H : Set ({u : ℝ≥0 // u ≤ s} → ℕ) := {p | p ⟨s, le_rfl⟩ = m ∧ p ∈ B}
  have hH : MeasurableSet H :=
    ((measurableSet_singleton m).preimage (measurable_pi_apply _)).inter hB
  have hseq := measurable_pi_iff.mpr hE
  have hf : Measurable (sourcePoissonIidShift E s) :=
    (measurable_sourcePoissonShiftedPath s).comp hseq
  have hg : Measurable (sourcePoissonIidPast E s) :=
    (measurable_sourcePoissonPast s).comp hseq
  have hc : MeasurableSet {ω | sourcePoissonIidPath E ω s = m} :=
    (measurableSet_singleton m).preimage ((measurable_sourcePoissonCount s).comp hseq)
  have hA : MeasurableSet A := hc.inter (hB.preimage hg)
  have he : sourcePoissonIidPast E s ⁻¹' H = A := rfl
  have hi := sourcePoisson_iid_shifted_independent_past P E hE rate hr hlaw hind s
  have hres := sourcePoisson_independent_restricted_law P _ _ hf hg hi H hH
  rw [he] at hres
  have hec := sourcePoisson_iid_future_on_count P E hE rate hr hlaw hind s m
  have hec' : ∀ᵐ ω ∂P, ω ∈ {ω | sourcePoissonIidPath E ω s = m} →
      sourcePoissonIidFuture E s ω = sourcePoissonAddStart m (sourcePoissonIidShift E s ω) :=
    (ae_restrict_iff' hc).mp hec
  have hae : sourcePoissonIidFuture E s =ᵐ[P.restrict A]
      (fun ω => sourcePoissonAddStart m (sourcePoissonIidShift E s ω)) := by
    filter_upwards [ae_restrict_of_ae hec', ae_restrict_mem hA] with ω hh hω
    exact hh hω.1
  calc
    (P.restrict A).map (sourcePoissonIidFuture E s) =
        (P.restrict A).map (fun ω => sourcePoissonAddStart m (sourcePoissonIidShift E s ω)) :=
      Measure.map_congr hae
    _ = ((P.restrict A).map (sourcePoissonIidShift E s)).map (sourcePoissonAddStart m) := by
      rw [Measure.map_map (measurable_sourcePoissonAddStart m) hf]
      rfl
    _ = (P A • P.map (sourcePoissonIidShift E s)).map (sourcePoissonAddStart m) := by rw [hres]
    _ = P A • sourcePoissonStartedLaw rate m := by
      rw [Measure.map_smul (P A) (measurable_sourcePoissonAddStart m).aemeasurable,
        (sourcePoisson_iid_shifted_law P E hE rate hr hlaw hind s).map_eq]
      rfl

end ProSto.Poisson
