import ProSto.Markov.FiniteSourceClassRestriction

/-! Source `rec-fini` clause (ii): each actual recurrent class carries a unique
ambient invariant probability, obtained by restricting its actual kernel and
extending its unique finite irreducible invariant probability by zero. -/
open MeasureTheory Set Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

def sourceClassWeightExtend (C : Set E) (μ : C → ℝ≥0∞) (y : E) : ℝ≥0∞ :=
  if hy : y∈C then μ ⟨y,hy⟩ else 0

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E] in
theorem sourceClassWeightExtend_sum (C : Set E) (μ : C → ℝ≥0∞) :
    (∑' y,sourceClassWeightExtend C μ y)=∑' y,μ y := by
  have hs : Function.support (sourceClassWeightExtend C μ) ⊆ C := by
    intro y hy
    by_contra hn
    exact hy (by simp [sourceClassWeightExtend,hn])
  rw [← tsum_subtype_eq_of_support_subset hs]
  apply tsum_congr
  intro y
  simp [sourceClassWeightExtend,y.prop]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E] in
theorem sourceClassWeightExtend_invariant (K : E → E → ℝ≥0∞) (C : Set E)
    (hclosed : ∀ u∈C,∀ v,v∉C → K u v=0) (μ : C → ℝ≥0∞)
    (hμ : InvariantENNWeight (sourceRestrictedKernel K C) μ) :
    InvariantENNWeight K (sourceClassWeightExtend C μ) := by
  intro y
  by_cases hy : y∈C
  · calc
      (∑' z,K z y*sourceClassWeightExtend C μ z) =
          ∑' z : C,K z y*sourceClassWeightExtend C μ z := by
        symm
        apply tsum_subtype_eq_of_support_subset (s:=C)
          (f:=fun z : E => K z y*sourceClassWeightExtend C μ z)
        intro z hz
        by_contra hn
        exact hz (by simp [sourceClassWeightExtend,hn])
      _ = ∑' z : C,K z y*μ z := by
        apply tsum_congr
        intro z
        simp [sourceClassWeightExtend,z.prop]
      _ = μ ⟨y,hy⟩ := hμ ⟨y,hy⟩
      _ = sourceClassWeightExtend C μ y := by simp [sourceClassWeightExtend,hy]
  · rw [show sourceClassWeightExtend C μ y=0 by simp [sourceClassWeightExtend,hy]]
    apply ENNReal.tsum_eq_zero.mpr
    intro z
    by_cases hz : z∈C
    · simp [hclosed z hz y hy]
    · simp [sourceClassWeightExtend,hz]

omit [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E] in
theorem sourceClassWeight_restrict_invariant (K : E → E → ℝ≥0∞) (C : Set E)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (hs : ∀ y,y∉C → μ y=0) :
    InvariantENNWeight (sourceRestrictedKernel K C) (fun y : C => μ y) := by
  intro y
  change (∑' z : C,K z y*μ z)=μ y
  rw [tsum_subtype_eq_of_support_subset (s:=C) (f:=fun z => K z y*μ z)]
  · exact hμ y
  · intro z hz
    by_contra hn
    exact hz (by simp [hs z hn])

/-- The chosen law is the unique invariant probability of the actual
restricted stochastic irreducible kernel. -/
def sourceRecurrentClassProbability [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) (hx : sourceStateRecurrent K hK x) : E → ℝ≥0∞ :=
  sourceClassWeightExtend (sourceCommunicationClass K x)
    (Classical.choose (finite_source_class_unique_probability K hK x hx))

theorem sourceRecurrentClassProbability_properties [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) (hx : sourceStateRecurrent K hK x) :
    InvariantENNWeight K (sourceRecurrentClassProbability K hK x hx) ∧
      (∑' y,sourceRecurrentClassProbability K hK x hx y)=1 ∧
      (∀ y,y∉sourceCommunicationClass K x → sourceRecurrentClassProbability K hK x hx y=0) := by
  have hp := (Classical.choose_spec (finite_source_class_unique_probability K hK x hx)).1
  refine ⟨sourceClassWeightExtend_invariant K _ (sourceRecurrentClass_row_support K hK x hx) _ hp.1,?_,?_⟩
  · unfold sourceRecurrentClassProbability
    rw [sourceClassWeightExtend_sum,hp.2]
  · intro y hy
    simp [sourceRecurrentClassProbability,sourceClassWeightExtend,hy]

/-- Uniqueness is among ambient invariant probabilities supported on the
class, not among all invariant probabilities of a reducible kernel. -/
theorem sourceRecurrentClassProbability_unique [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) (hx : sourceStateRecurrent K hK x)
    (μ : E → ℝ≥0∞) (hμ : InvariantENNWeight K μ) (hprob : (∑' y,μ y)=1)
    (hs : ∀ y,y∉sourceCommunicationClass K x → μ y=0) :
    μ=sourceRecurrentClassProbability K hK x hx := by
  let C := sourceCommunicationClass K x
  have hres := sourceClassWeight_restrict_invariant K C μ hμ hs
  have hsum : (∑' y : C,μ y)=1 := by
    rw [tsum_subtype_eq_of_support_subset (s:=C) (f:=μ)]
    · exact hprob
    · intro y hy
      by_contra hn
      exact hy (hs y hn)
  have huniq := (Classical.choose_spec (finite_source_class_unique_probability K hK x hx)).2
    (fun y : C => μ y) ⟨hres,hsum⟩
  funext y
  change μ y=sourceClassWeightExtend C (Classical.choose (finite_source_class_unique_probability K hK x hx)) y
  by_cases hy : y∈C
  · have he := congrFun huniq ⟨y,hy⟩
    simpa [sourceClassWeightExtend,hy] using he
  · simp [sourceClassWeightExtend,hy,hs y hy]

/-- Each class probability charges exactly its recurrent class. -/
theorem sourceRecurrentClassProbability_pos_iff [Finite E] (K : E → E → ℝ≥0∞)
    (hK : ∀ z,∑' y,K z y=1) (x : E) (hx : sourceStateRecurrent K hK x) (y : E) :
    0<sourceRecurrentClassProbability K hK x hx y ↔ y∈sourceCommunicationClass K x := by
  let π := Classical.choose (finite_source_class_unique_probability K hK x hx)
  have hp := (Classical.choose_spec (finite_source_class_unique_probability K hK x hx)).1
  by_cases hy : y∈sourceCommunicationClass K x
  · constructor
    · exact fun _ => hy
    · intro _
      change 0<sourceClassWeightExtend (sourceCommunicationClass K x) π y
      simp only [sourceClassWeightExtend,hy,dite_eq_left]
      exact invariantENNWeight_pos_of_irreducible _ π hp.1
        (probabilityENNWeight_finite_nonzero π hp.2).2
        (sourceRecurrentClass_restricted_irreducible K hK x hx) ⟨y,hy⟩
  · simp [((sourceRecurrentClassProbability_properties K hK x hx).2.2 y hy),hy]

end ProSto.Markov
