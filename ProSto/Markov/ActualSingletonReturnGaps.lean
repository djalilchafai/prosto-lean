import ProSto.Markov.RecurrentSingletonRegeneration
import Mathlib.Probability.IdentDistrib

/-! Source `ergoret`: actual inter-return lengths and their iid law, obtained
from recurrent singleton regeneration. Infinity is assigned a fallback only
in these natural-valued variables; recurrence proves that fallback null. -/
open MeasureTheory ProbabilityTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

def singletonReturnNat (x : E) (k : ℕ) (ω : ℕ → E) : ℕ :=
  (actualSuccessiveSetReturnTime ({x} : Set E) k ω).untopD 0

def singletonReturnGap (x : E) (k : ℕ) (ω : ℕ → E) : ℕ :=
  singletonReturnNat x (k+1) ω - singletonReturnNat x k ω

theorem singletonReturnNat_of_some (x : E) (k t : ℕ) (ω : ℕ → E)
    (ht : actualSuccessiveSetReturn {x} k ω = some t) :
    singletonReturnNat x k ω = t := by
  simp [singletonReturnNat, actualSuccessiveSetReturnTime, ht]
  rfl

@[simp] theorem singletonReturnNat_zero (x : E) (ω : ℕ → E) :
    singletonReturnNat x 0 ω = 0 := by
  simp [singletonReturnNat, actualSuccessiveSetReturnTime]

theorem singletonReturnNat_measurable_stopped (x : E) (j k : ℕ) (hjk : j ≤ k) :
    Measurable[(actualSuccessiveSetReturnTime_isStoppingTime {x} k).measurableSpace]
      (singletonReturnNat x j) := by
  have hj := actualSuccessiveSetReturnTime_isStoppingTime ({x} : Set E) j
  have hk := actualSuccessiveSetReturnTime_isStoppingTime ({x} : Set E) k
  have ht := hj.measurable.mono
    (hj.measurableSpace_mono hk (fun ω => actualSuccessiveSetReturnTime_monotone {x} ω hjk)) le_rfl
  exact (measurable_of_countable (fun t : WithTop ℕ => t.untopD 0)).comp ht

theorem singletonReturnGap_measurable_stopped (x : E) (j k : ℕ) (hjk : j+1 ≤ k) :
    Measurable[(actualSuccessiveSetReturnTime_isStoppingTime {x} k).measurableSpace]
      (singletonReturnGap x j) :=
  (singletonReturnNat_measurable_stopped x (j+1) k hjk).sub
    (singletonReturnNat_measurable_stopped x j k (by omega))

theorem singletonReturnGap_measurable (x : E) (k : ℕ) :
    Measurable (singletonReturnGap x k) :=
  (singletonReturnGap_measurable_stopped x k (k+1) le_rfl).mono
    (actualSuccessiveSetReturnTime_isStoppingTime {x} (k+1)).measurableSpace_le le_rfl

/-- The first gap is the actual first positive singleton hit, without a time
zero visit being counted as a return. -/
theorem singletonReturnGap_zero_of_hit (x : E) (ω : ℕ → E) (u : ℕ)
    (hu : actualFirstPositiveSetHit {x} ω = some u) :
    singletonReturnGap x 0 ω = u := by
  have ht := actualSuccessiveSetReturn_step ({x} : Set E) 0 0 ω
    (actualSuccessiveSetReturn_zero {x} ω)
  simp only [zero_add, hu, Option.map_some] at ht
  rw [singletonReturnGap, singletonReturnNat_zero, Nat.sub_zero]
  exact singletonReturnNat_of_some x 1 u ω ht

/-- On the recurrent probability-one set, each gap is exactly the first gap
of the fresh shifted path. -/
theorem singletonReturnGap_eq_fresh_ae
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (k : ℕ) :
    singletonReturnGap x k =ᵐ[(canonicalSourceLawFrom K hK x).measure]
      fun ω => singletonReturnGap x 0
        (sourceMarkovStoppedShift (finiteSetCanonicalSourceProcess K hK x)
          (actualSuccessiveSetReturnTime {x} k) x ω) := by
  filter_upwards [canonical_recurrent_successiveSingletonReturns_finite_ae K hK x hrec] with ω hω
  obtain ⟨t, ht, _⟩ := hω k
  obtain ⟨s, hs, _⟩ := hω (k+1)
  have hstep := actualSuccessiveSetReturn_step ({x} : Set E) k t ω ht
  have hshift : sourceMarkovStoppedShift (finiteSetCanonicalSourceProcess K hK x)
      (actualSuccessiveSetReturnTime {x} k) x ω = fun i => ω (t+i) := by
    funext i
    simp [sourceMarkovStoppedShift, generalPathRandomTimeShift,
      finiteSetCanonicalSourceProcess, actualSuccessiveSetReturnTime, ht]
  rw [hshift]
  cases hu : actualFirstPositiveSetHit {x} (fun i => ω (t+i)) with
  | none => rw [hu, Option.map_none, hs] at hstep; contradiction
  | some u =>
    rw [hu, Option.map_some, hs] at hstep
    have hsu : s = t+u := Option.some.inj hstep
    rw [singletonReturnGap, singletonReturnNat_of_some x (k+1) s ω hs,
      singletonReturnNat_of_some x k t ω ht, hsu, Nat.add_sub_cancel_left]
    exact (singletonReturnGap_zero_of_hit x _ u hu).symm

/-- Every inter-return length has the same distribution as the first. -/
theorem singletonReturnGap_identDistrib
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (k : ℕ) :
    IdentDistrib (singletonReturnGap x k) (singletonReturnGap x 0)
      (canonicalSourceLawFrom K hK x).measure (canonicalSourceLawFrom K hK x).measure := by
  let S := finiteSetCanonicalSourceProcess K hK x
  let T := actualSuccessiveSetReturnTime ({x} : Set E) k
  let shift := sourceMarkovStoppedShift S T x
  have hm : Measurable shift := measurable_generalPathRandomTimeShift S.trajectory
    (sourceMarkovProcess_coordinate_measurable S) T
    (actualSuccessiveSetReturnTime_isStoppingTime {x} k) x
  have hmap := (canonical_recurrent_singleton_regeneration K hK x hrec k).1
  refine ⟨(singletonReturnGap_measurable x k).aemeasurable,
    (singletonReturnGap_measurable x 0).aemeasurable, ?_⟩
  rw [Measure.map_congr (singletonReturnGap_eq_fresh_ae K hK x hrec k)]
  change Measure.map (singletonReturnGap x 0 ∘ shift) S.measure = _
  rw [← Measure.map_map (singletonReturnGap_measurable x 0) hm, hmap]

/-- A gap is independent of all events already known at its initial return. -/
theorem singletonReturnGap_stopped_factorization
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) (k : ℕ)
    (A : Set (ℕ → E))
    (hA : MeasurableSet[(actualSuccessiveSetReturnTime_isStoppingTime {x} k).measurableSpace] A)
    (C : Set ℕ) :
    (canonicalSourceLawFrom K hK x).measure ((singletonReturnGap x k) ⁻¹' C ∩ A) =
      (canonicalSourceLawFrom K hK x).measure ((singletonReturnGap x k) ⁻¹' C) *
        (canonicalSourceLawFrom K hK x).measure A := by
  let shift := sourceMarkovStoppedShift (finiteSetCanonicalSourceProcess K hK x)
    (actualSuccessiveSetReturnTime {x} k) x
  let B := (singletonReturnGap x 0 ∘ shift) ⁻¹' C
  have hB : MeasurableSet[MeasurableSpace.comap shift MeasurableSpace.pi] B :=
    ((singletonReturnGap_measurable x 0).comp (comap_measurable shift)) (Set.to_countable C).measurableSet
  have hind := (canonical_recurrent_singleton_regeneration K hK x hrec k).2
  rw [Indep_iff] at hind
  have hh := hind B A hB hA
  have he : (singletonReturnGap x k) ⁻¹' C =ᵐ[(canonicalSourceLawFrom K hK x).measure] B := by
    filter_upwards [singletonReturnGap_eq_fresh_ae K hK x hrec k] with ω hω
    apply propext
    change singletonReturnGap x k ω ∈ C ↔ singletonReturnGap x 0 (shift ω) ∈ C
    change singletonReturnGap x k ω = singletonReturnGap x 0 (shift ω) at hω
    rw [hω]
  rw [measure_congr (he.inter (Filter.Eventually.of_forall fun _ => rfl)), measure_congr he]
  exact hh

/-- Mutual independence is derived by ordering a finite collection of gaps
and applying the stopped-past factorization at its last initial return. -/
theorem singletonReturnGap_iIndepFun
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E)
    (hrec : sourceStateRecurrent K hK x) :
    iIndepFun (singletonReturnGap x) (canonicalSourceLawFrom K hK x).measure := by
  letI := (canonicalSourceLawFrom K hK x).probability
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s
  induction s using Finset.induction_on_max with
  | empty => intro sets hm; simp
  | insert k s hlt ih =>
    intro sets hm
    have hnot : k ∉ s := by intro hk; exact (lt_irrefl k) (hlt k hk)
    have hA : MeasurableSet[(actualSuccessiveSetReturnTime_isStoppingTime {x} k).measurableSpace]
        (⋂ j ∈ s, (singletonReturnGap x j) ⁻¹' sets j) := by
      apply Finset.measurableSet_biInter
      intro j hj
      exact (singletonReturnGap_measurable_stopped x j k (by have := hlt j hj; omega)) (hm j (Finset.mem_insert_of_mem hj))
    rw [Finset.set_biInter_insert, Finset.prod_insert hnot,
      singletonReturnGap_stopped_factorization K hK x hrec k _ hA]
    rw [ih (fun j hj => hm j (Finset.mem_insert_of_mem hj))]

end ProSto.Markov
