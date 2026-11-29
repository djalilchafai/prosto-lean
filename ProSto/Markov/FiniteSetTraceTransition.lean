import ProSto.Markov.FiniteSetPositiveHit

/-! `critrecpos`: actual transition probabilities of the return trace on F.
The stochastic-row assertion is derived from the original finite-mean-hit
premise; it is not an interface assumed about an embedded process. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

theorem measurableSet_actualFirstPositiveSetHit_fiber (F : Set E) (n : ℕ) :
    MeasurableSet {ω : ℕ → E | actualFirstPositiveSetHit F ω=some n} := by
  have hT := actualPositiveSetHitTime_isStoppingTime F
  have h := hT.measurableSpace_le _ (hT.measurableSet_eq' n)
  convert h using 1
  ext ω
  cases ht : actualFirstPositiveSetHit F ω <;> simp [actualPositiveSetHitTime,ht]

/-- The endpoint event at the literal first positive hit. -/
def positiveSetHitEndpoint (F : Set E) (y : E) : Set (ℕ → E) :=
  {ω | ∃ t,actualFirstPositiveSetHit F ω=some t ∧ ω t=y}

theorem positiveSetHitEndpoint_measurable (F : Set E) (y : E) :
    MeasurableSet (positiveSetHitEndpoint F y) := by
  have he : positiveSetHitEndpoint F y=⋃ t : ℕ,
      {ω : ℕ → E | actualFirstPositiveSetHit F ω=some t} ∩ {ω | ω t=y} := by
    ext ω
    simp [positiveSetHitEndpoint]
  rw [he]
  exact MeasurableSet.iUnion fun t =>
    (measurableSet_actualFirstPositiveSetHit_fiber F t).inter
      ((measurableSet_singleton y).preimage (measurable_pi_apply t))

/-- The embedded transition is the actual first-hit endpoint probability. -/
def finiteSetTraceTransition (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1)
    (F : Set E) : F → F → ℝ≥0∞ :=
  fun x y => (canonicalSourceLawFrom K hK x).measure (positiveSetHitEndpoint F y)

theorem positiveSetHitEndpoint_pairwiseDisjoint (F : Set E) :
    Pairwise (fun y z : F => Disjoint (positiveSetHitEndpoint F y) (positiveSetHitEndpoint F z)) := by
  intro y z hyz
  rw [Set.disjoint_left]
  rintro ω ⟨t,ht,hyt⟩ ⟨s,hs,hzs⟩
  have hts : t=s := Option.some.inj (ht.symm.trans hs)
  subst s
  exact hyz (Subtype.ext (hyt.symm.trans hzs))

theorem positiveSetHitEndpoint_iUnion (F : Set E) :
    (⋃ y : F,positiveSetHitEndpoint F y)=
      {ω : ℕ → E | ∃ t,actualFirstPositiveSetHit F ω=some t} := by
  ext ω
  constructor
  · intro h
    obtain ⟨y,t,ht,_⟩ := Set.mem_iUnion.mp h
    exact ⟨t,ht⟩
  · rintro ⟨t,ht⟩
    have hs := actualFirstPositiveSetHit_spec F ω
    rw [ht] at hs
    exact Set.mem_iUnion.mpr ⟨⟨ω t,hs.2.1⟩,t,ht,rfl⟩

/-- Exact row mass even without any recurrence hypothesis. -/
theorem finiteSetTraceTransition_row_sum_eq_hit_probability
    (K : E → E → ℝ≥0∞) (hK : ∀ z,∑' y,K z y=1) (F : Set E) (x : F) :
    (∑' y : F,finiteSetTraceTransition K hK F x y)=
      (canonicalSourceLawFrom K hK x).measure
        {ω | ∃ t,actualFirstPositiveSetHit F ω=some t} := by
  rw [← positiveSetHitEndpoint_iUnion F,
    measure_iUnion (positiveSetHitEndpoint_pairwiseDisjoint F)
      (fun y => positiveSetHitEndpoint_measurable F y)]
  rfl

/-- The original finite-mean assumption makes the trace transition stochastic. -/
theorem finiteSetTraceTransition_row_sum (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (F : Set E)
    (hmean : ∀ x∈F,canonicalMeanPositiveSetHit K hK F x<⊤) :
    ∀ x : F,∑' y : F,finiteSetTraceTransition K hK F x y=1 := by
  intro x
  letI := (canonicalSourceLawFrom K hK x).probability
  rw [finiteSetTraceTransition_row_sum_eq_hit_probability]
  apply (mem_ae_iff_prob_eq_one ?_).mp
  · exact canonical_positiveSetHit_ae_of_mean_lt_top K hK F x (hmean x x.prop)
  · rw [← positiveSetHitEndpoint_iUnion F]
    exact MeasurableSet.iUnion fun y => positiveSetHitEndpoint_measurable F y

end ProSto.Markov
