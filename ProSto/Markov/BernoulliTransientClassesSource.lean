import ProSto.Markov.OneWayAccessibilityTransientSource
import ProSto.Markov.RecurrentClassCaptureAlternativeSource

/-! Refined ch-markov.tex:924–927, using the literal cumulative-gains
Bernoulli kernel of lines 472–488. No iid increment theorem is claimed here:
the original source Markov model is built from its printed initial law and
transition rows. The allowed positive parameter includes the boundary p=1. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- Without any recurrent state, the structural capture predicate is false
on every path. This does not assert pointwise absence of null transitions. -/
theorem source_noRecurrentState_neverCaptured_source
    {E : Type*} [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (hK : ∀ x,∑' y,K x y=1)
    (h : ∀ x,¬sourceStateRecurrent K hK x) :
    ∀ ω : ℕ → E,¬sourcePathCapturedByRecurrentClass K hK ω := by
  rintro ω ⟨n,hn,_⟩
  exact h (ω n) hn

def sourceBernoulliKernel (p : ℝ) (x y : ℕ) : ℝ≥0∞ :=
  (if y=x then ENNReal.ofReal (1-p) else 0)+
    (if y=x+1 then ENNReal.ofReal p else 0)

theorem sourceBernoulliKernel_entries (p : ℝ) (x y : ℕ) :
    sourceBernoulliKernel p x y=
      if y=x+1 then ENNReal.ofReal p else
        if y=x then ENNReal.ofReal (1-p) else 0 := by
  by_cases h : y=x+1
  · simp [sourceBernoulliKernel,h]
  · simp [sourceBernoulliKernel,h]

theorem sourceBernoulliKernel_rows (p : ℝ) (hp0 : 0≤p) (hp1 : p≤1) (x : ℕ) :
    ∑' y,sourceBernoulliKernel p x y=1 := by
  simp only [sourceBernoulliKernel,ENNReal.tsum_add]
  simp only [tsum_ite_eq]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0]
  norm_num

private theorem bernoulli_power_no_descent (p : ℝ) (n x y : ℕ) (hy : y<x) :
    countableKernelPower (sourceBernoulliKernel p) n x y=0 := by
  induction n generalizing y with
  | zero => simp [countableKernelPower,show x≠y by omega]
  | succ n ih =>
    change (∑' z,countableKernelPower (sourceBernoulliKernel p) n x z*
      sourceBernoulliKernel p z y)=0
    apply ENNReal.tsum_eq_zero.mpr
    intro z
    by_cases hz : z<x
    · rw [ih z hz,zero_mul]
    · have h1 : y≠z := by omega
      have h2 : y≠z+1 := by omega
      simp [sourceBernoulliKernel,h1,h2]

theorem sourceBernoulliKernel_forward (p : ℝ) (hp : 0<p) (x y : ℕ) (hxy : x<y) :
    sourceKernelLeads (sourceBernoulliKernel p) x y := by
  have hedge (z : ℕ) : sourceKernelLeads (sourceBernoulliKernel p) z (z+1) := by
    refine ⟨1,by omega,?_⟩
    rw [countableKernelPower_one]
    simpa [sourceBernoulliKernel] using ENNReal.ofReal_pos.mpr hp
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt hxy
  clear hxy
  induction d with
  | zero => simpa using hedge x
  | succ d ih =>
    have h := sourceKernelLeads_trans (sourceBernoulliKernel p) ih (hedge (x+(d+1)))
    simpa [Nat.add_assoc] using h

theorem sourceBernoulliKernel_no_backward (p : ℝ) (x y : ℕ) (hxy : x<y) :
    ¬sourceKernelLeads (sourceBernoulliKernel p) y x := by
  rintro ⟨n,_,hn⟩
  rw [bernoulli_power_no_descent p n y x hxy] at hn
  exact (lt_irrefl 0 hn)

theorem sourceBernoulliKernel_singleton_classes (p : ℝ) (x : ℕ) :
    sourceCommunicationClass (sourceBernoulliKernel p) x={x} := by
  ext y
  change sourceKernelCommunicates (sourceBernoulliKernel p) x y ↔ y=x
  constructor
  · rintro (h|⟨hxy,hyx⟩)
    · exact h.symm
    · by_contra h
      rcases lt_or_gt_of_ne h with hlt|hgt
      · exact sourceBernoulliKernel_no_backward p y x hlt hxy
      · exact sourceBernoulliKernel_no_backward p x y hgt hyx
  · rintro rfl
    exact sourceKernelCommunicates_refl _ _

theorem sourceBernoulliKernel_all_transient
    (p : ℝ) (hp : 0<p) (hp1 : p≤1) :
    ∀ x,sourceStateTransient (sourceBernoulliKernel p)
      (sourceBernoulliKernel_rows p hp.le hp1) x := by
  intro x
  exact canonical_oneWayAccessibility_transient_source _ _ x (x+1)
    (sourceBernoulliKernel_forward p hp x (x+1) (by omega))
    (sourceBernoulliKernel_no_backward p x (x+1) (by omega))

/-- Distinct literal communication classes are indexed by ℕ, so their
collection is countably infinite; every class consists of one transient
state for positive p. -/
theorem sourceBernoulliKernel_countablyInfinite_classes (p : ℝ) :
    Function.Injective (sourceCommunicationClass (sourceBernoulliKernel p)) ∧
    (Set.range (sourceCommunicationClass (sourceBernoulliKernel p))).Countable ∧
    (Set.range (sourceCommunicationClass (sourceBernoulliKernel p))).Infinite := by
  have hi : Function.Injective (sourceCommunicationClass (sourceBernoulliKernel p)) := by
    intro x y h
    rw [sourceBernoulliKernel_singleton_classes,sourceBernoulliKernel_singleton_classes] at h
    simpa using h
  exact ⟨hi,Set.countable_range _,Set.infinite_range_of_injective hi⟩

/-- The printed CM(ℕ,δ₀,P), constructed from raw rows rather than a supplied
path law or recurrence contract. Its underlying Ω is the actual path space. -/
def sourceBernoulliProcess (p : ℝ) (hp : 0<p) (hp1 : p≤1) :
    SourceMarkovProcess (ℕ → ℕ) ℕ :=
  sourceMarkovProcess_from_initial_kernel (fun x => if x=0 then 1 else 0)
    (by simp) (sourceBernoulliKernel p) (sourceBernoulliKernel_rows p hp.le hp1)

/-- Actual steps in the raw source model are holding or one-unit increases
on a common probability-one set. Invalid null paths are not erased. -/
theorem sourceBernoulliProcess_actual_steps_source
    (p : ℝ) (hp : 0<p) (hp1 : p≤1) :
    ∀ᵐ ω ∂(sourceBernoulliProcess p hp hp1).measure,∀ n,
      (sourceBernoulliProcess p hp hp1).trajectory ω (n+1)=
        (sourceBernoulliProcess p hp hp1).trajectory ω n ∨
      (sourceBernoulliProcess p hp hp1).trajectory ω (n+1)=
        (sourceBernoulliProcess p hp hp1).trajectory ω n+1 := by
  filter_upwards [sourceMarkovProcess_estimP_positive_edges_ae (sourceBernoulliProcess p hp hp1)]
    with ω hω
  intro n
  by_contra h
  have hh := hω n
  change 0<sourceBernoulliKernel p _ _ at hh
  simp only [not_or] at h
  simp only [sourceBernoulliKernel,ite_eq_right h.1,ite_eq_right h.2,add_zero] at hh
  exact (lt_irrefl 0 hh)

/-- No recurrent class can capture this actual original process. The event
is the structural no-capture event, not a pointwise valid-transition claim. -/
theorem sourceBernoulliProcess_neverCaptured_source
    (p : ℝ) (hp : 0<p) (hp1 : p≤1) :
    (∀ x,¬sourceStateRecurrent (sourceBernoulliProcess p hp hp1).transition
      (sourceBernoulliProcess p hp hp1).transition_row_sum x) ∧
    (sourceBernoulliProcess p hp hp1).measure {ω |
      ¬sourcePathCapturedByRecurrentClass (sourceBernoulliProcess p hp hp1).transition
        (sourceBernoulliProcess p hp hp1).transition_row_sum
        ((sourceBernoulliProcess p hp hp1).trajectory ω)}=1 := by
  have hn (x : ℕ) : ¬sourceStateRecurrent (sourceBernoulliKernel p)
      (sourceBernoulliKernel_rows p hp.le hp1) x :=
    (sourceStateTransient_iff_not_recurrent _ _ _).mp
      (sourceBernoulliKernel_all_transient p hp hp1 x)
  refine ⟨hn,?_⟩
  have he : {ω : ℕ → ℕ |
      ¬sourcePathCapturedByRecurrentClass (sourceBernoulliProcess p hp hp1).transition
        (sourceBernoulliProcess p hp hp1).transition_row_sum
        ((sourceBernoulliProcess p hp hp1).trajectory ω)}=Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]
    exact source_noRecurrentState_neverCaptured_source _ _ hn _
  rw [he]
  exact (sourceBernoulliProcess p hp hp1).probability.measure_univ

/-- Original-space general part of source924–925. No recurrent states
implies probability-one noncapture, solely in the stated structural sense. -/
theorem sourceMarkov_noRecurrentState_neverCaptured_source
    {Ω E : Type*} [MeasurableSpace Ω] [Countable E] [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E]
    (S : SourceMarkovProcess Ω E)
    (h : ∀ x,¬sourceStateRecurrent S.transition S.transition_row_sum x) :
    S.measure {ω | ¬sourcePathCapturedByRecurrentClass S.transition S.transition_row_sum
      (S.trajectory ω)}=1 := by
  have he : {ω | ¬sourcePathCapturedByRecurrentClass S.transition S.transition_row_sum
      (S.trajectory ω)}=Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]
    exact source_noRecurrentState_neverCaptured_source _ _ h _
  rw [he]
  exact S.probability.measure_univ

/-- Assembled literal Bernoulli classification, for all source parameters
0<p≤1. This includes both the interior and deterministic boundary p=1. -/
theorem sourceBernoulli_infiniteTransientClasses_oneWay_neverCaptured_source
    (p : ℝ) (hp : 0<p) (hp1 : p≤1) :
    (∀ x,sourceCommunicationClass (sourceBernoulliKernel p) x={x}) ∧
    (Set.range (sourceCommunicationClass (sourceBernoulliKernel p))).Countable ∧
    (Set.range (sourceCommunicationClass (sourceBernoulliKernel p))).Infinite ∧
    (∀ x,sourceStateTransient (sourceBernoulliKernel p)
      (sourceBernoulliKernel_rows p hp.le hp1) x) ∧
    (∀ x y : ℕ,x<y → sourceKernelLeads (sourceBernoulliKernel p) x y ∧
      ¬sourceKernelLeads (sourceBernoulliKernel p) y x) ∧
    (sourceBernoulliProcess p hp hp1).measure {ω |
      ¬sourcePathCapturedByRecurrentClass (sourceBernoulliProcess p hp hp1).transition
        (sourceBernoulliProcess p hp hp1).transition_row_sum
        ((sourceBernoulliProcess p hp hp1).trajectory ω)}=1 := by
  exact ⟨sourceBernoulliKernel_singleton_classes p,
    (sourceBernoulliKernel_countablyInfinite_classes p).2.1,
    (sourceBernoulliKernel_countablyInfinite_classes p).2.2,
    sourceBernoulliKernel_all_transient p hp hp1,
    fun x y h => ⟨sourceBernoulliKernel_forward p hp x y h,
      sourceBernoulliKernel_no_backward p x y h⟩,
    (sourceBernoulliProcess_neverCaptured_source p hp hp1).2⟩

end ProSto.Markov
