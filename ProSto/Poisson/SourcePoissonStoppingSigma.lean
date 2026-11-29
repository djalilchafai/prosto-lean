import ProSto.Poisson.SourcePoissonNaturalFiltration

/-! Source `strong:markov:pp`: the literal ambient stopping sigma-algebra.
Mathlib additionally requires membership in the terminal natural sigma-field.
Only after intersection with {T<∞} is that extra requirement derived. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Poisson

set_option warn.classDefReducibility false in
def sourcePoissonStoppingSigma {Ω : Type*} [m : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 m) (T : Ω → ℝ≥0∞) (hT : IsStoppingTime ℱ T) : MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet[m] A ∧ ∀ t : ℝ≥0,
    MeasurableSet[ℱ t] (A ∩ {ω | T ω ≤ (t : ℝ≥0∞)})
  measurableSet_empty := by simp
  measurableSet_compl A hA := by
    refine ⟨hA.1.compl, fun t => ?_⟩
    have he : Aᶜ ∩ {ω | T ω ≤ (t : ℝ≥0∞)} =
        {ω | T ω ≤ (t : ℝ≥0∞)} \ (A ∩ {ω | T ω ≤ (t : ℝ≥0∞)}) := by
      ext ω
      simp
      tauto
    rw [he]
    exact (hT t).diff (hA.2 t)
  measurableSet_iUnion A hA := by
    refine ⟨MeasurableSet.iUnion fun n => (hA n).1, fun t => ?_⟩
    rw [Set.iUnion_inter]
    exact MeasurableSet.iUnion fun n => (hA n).2 t

theorem sourcePoissonStoppingSigma_measurable_iff {Ω : Type*} [m : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 m) (T : Ω → ℝ≥0∞) (hT : IsStoppingTime ℱ T) (A : Set Ω) :
    MeasurableSet[sourcePoissonStoppingSigma ℱ T hT] A ↔
      MeasurableSet[m] A ∧ ∀ t : ℝ≥0, MeasurableSet[ℱ t] (A ∩ {ω | T ω ≤ (t : ℝ≥0∞)}) := Iff.rfl

theorem sourcePoissonStoppingSigma_le {Ω : Type*} [m : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 m) (T : Ω → ℝ≥0∞) (hT : IsStoppingTime ℱ T) :
    sourcePoissonStoppingSigma ℱ T hT ≤ m := fun _ hA => hA.1

theorem sourcePoisson_finite_stop_union {Ω : Type*} (T : Ω → ℝ≥0∞) :
    {ω | T ω < ∞} = ⋃ n : ℕ, {ω | T ω ≤ ((n : ℝ≥0) : ℝ≥0∞)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt h.ne
    exact ⟨n, hn.le⟩
  · rintro ⟨n, hn⟩
    exact hn.trans_lt (ENNReal.coe_lt_top)

/-- The precise finite-event bridge to Mathlib's terminal-field convention. -/
theorem sourcePoisson_stoppingSigma_finite_transfer {Ω : Type*} [m : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 m) (T : Ω → ℝ≥0∞) (hT : IsStoppingTime ℱ T)
    (A : Set Ω) (hA : MeasurableSet[sourcePoissonStoppingSigma ℱ T hT] A) :
    MeasurableSet[hT.measurableSpace] (A ∩ {ω | T ω < ∞}) := by
  change MeasurableSet[⨆ t, ℱ t] (A ∩ {ω | T ω < ∞}) ∧ _
  constructor
  · rw [sourcePoisson_finite_stop_union, Set.inter_iUnion]
    exact MeasurableSet.iUnion fun n => (le_iSup (fun t => ℱ t) (n : ℝ≥0)) _ (hA.2 (n : ℝ≥0))
  · intro t
    change MeasurableSet[ℱ t] ((A ∩ {ω | T ω < ∞}) ∩ {ω | T ω ≤ (t : ℝ≥0∞)})
    have he : (A ∩ {ω | T ω < ∞}) ∩ {ω | T ω ≤ (t : ℝ≥0∞)} =
        A ∩ {ω | T ω ≤ (t : ℝ≥0∞)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, h.2.trans_lt ENNReal.coe_lt_top⟩, h.2⟩
    exact he.symm ▸ hA.2 t

end ProSto.Poisson
