import ProSto.Markov.ConstructCmGeneralSpaceStoppedSection

/-!
# Summing the general-space stopped slices

Source: `ch-markov.tex:634–649`. The preceding module transfers each fixed
time slice through the path-law map. This file sums those disjoint slices over
finite stopping times and obtains the unnormalised weak-Markov identity for a
finite suffix cylinder on a general probability space. The path-law equality
with the canonical `construct-cm` law remains an explicit input; this module
does not derive it from a process specified only by its transition kernel.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- The t-th slice of the stopped event and a finite suffix cylinder. -/
def generalPathStoppedSliceSuffixEvent
    (X : Ω → ℕ → E) (T : Ω → WithTop ℕ) (A : Set Ω)
    (t m : ℕ) (b : Fin (m + 1) → E) : Set Ω :=
  (A ∩ {ω | T ω = (t : WithTop ℕ)}) ∩
    {ω | generalPathSuffixSegment X t m ω = b}

/-- The t-th slice of the stopped event and the prescribed state at time t. -/
def generalPathStoppedSliceEndpoint
    (X : Ω → ℕ → E) (T : Ω → WithTop ℕ) (A : Set Ω)
    (t : ℕ) (x : E) : Set Ω :=
  (A ∩ {ω | T ω = (t : WithTop ℕ)}) ∩ {ω | X ω t = x}

/-- Countable union of the disjoint finite-time suffix slices; it is the
event `{T<∞, A, shifted path begins with b}` written in the source's
decomposition by `{T=t}`. -/
def generalPathStoppedSuffixEvent
    (X : Ω → ℕ → E) (T : Ω → WithTop ℕ) (A : Set Ω)
    (m : ℕ) (b : Fin (m + 1) → E) : Set Ω :=
  ⋃ t : ℕ, generalPathStoppedSliceSuffixEvent X T A t m b

/-- Countable union of the disjoint finite-time endpoint slices. -/
def generalPathStoppedEndpointEvent
    (X : Ω → ℕ → E) (T : Ω → WithTop ℕ) (A : Set Ω) (x : E) : Set Ω :=
  ⋃ t : ℕ, generalPathStoppedSliceEndpoint X T A t x

/-- At each fixed stopping time t, the suffix-cylinder probability is the
endpoint-slice probability times the transition weight. The common finite
prefix sum cancels algebraically; the endpoint `A∩{T=t}` section is obtained
from the general-space stopped-section theorem, not postulated. -/
theorem generalPathStoppedSlice_suffix_eq_endpoint_mul
    (X : Ω → ℕ → E) (hXcoord : ∀ i, Measurable (fun ω => X ω i))
    (hX : Measurable X) (μ : Measure Ω) (μpath : Measure (ℕ → E))
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (default : E) (hLaw : Measure.map X μ = μpath)
    (hPathLaw : μpath =
      ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
    (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (generalPathNaturalFiltration X hXcoord) T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (t m : ℕ) (b : Fin (m + 1) → E) :
    μ (generalPathStoppedSliceSuffixEvent X T A t m b) =
      μ (generalPathStoppedSliceEndpoint X T A t (b 0)) *
        (∏ j : Fin m, K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)) := by
  classical
  have hSuffix := generalPathStoppedSlice_suffixCylinder X hXcoord hX μ μpath
    ν hν K hK default hLaw hPathLaw T hT A hA t m b
  let bHead : Fin 1 → E := fun _ => b 0
  have hEndpointRaw := generalPathStoppedSlice_suffixCylinder X hXcoord hX μ μpath
    ν hν K hK default hLaw hPathLaw T hT A hA t 0 bHead
  have hHeadEvent : {ω | generalPathSuffixSegment X t 0 ω = bHead} =
      {ω | X ω t = b 0} := by
    ext ω
    constructor
    · intro h
      have h0 := congrFun h ⟨0, by omega⟩
      simpa [generalPathSuffixSegment, bHead] using h0
    · intro h
      funext j
      have hj : j = (⟨0, by omega⟩ : Fin 1) := Fin.ext (by omega)
      subst j
      simpa [generalPathSuffixSegment, bHead] using h
  have hEndpoint : μ (generalPathStoppedSliceEndpoint X T A t (b 0)) =
      ∑' a : {a : Fin (t + 1) → E //
        a ∈ Classical.choose (generalPathStoppedEvent_section X hXcoord T hT A hA t) ∧
        a (Fin.last t) = b 0},
        constructCmEFinitePathWeight ν K t a.val := by
    simpa [generalPathStoppedSliceEndpoint, hHeadEvent, bHead,
      Finset.prod_empty] using hEndpointRaw
  have hSuffix' : μ (generalPathStoppedSliceSuffixEvent X T A t m b) =
      (∑' a : {a : Fin (t + 1) → E //
        a ∈ Classical.choose (generalPathStoppedEvent_section X hXcoord T hT A hA t) ∧
        a (Fin.last t) = b 0},
        constructCmEFinitePathWeight ν K t a.val) *
        (∏ j : Fin m, K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)) := by
    simpa [generalPathStoppedSliceSuffixEvent] using hSuffix
  rw [hSuffix', hEndpoint]

/-- The source sum over `{T=t}` on a general probability space. The events
are expressed as the countable unions of their finite-time slices, so their
disjointness and measurability are explicit in the proof. -/
theorem generalPathStopped_suffixCylinder_sum
    (X : Ω → ℕ → E) (hXcoord : ∀ i, Measurable (fun ω => X ω i))
    (hX : Measurable X) (μ : Measure Ω) (μpath : Measure (ℕ → E))
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (default : E) (hLaw : Measure.map X μ = μpath)
    (hPathLaw : μpath =
      ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
    (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (generalPathNaturalFiltration X hXcoord) T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (m : ℕ) (b : Fin (m + 1) → E) :
    μ (generalPathStoppedSuffixEvent X T A m b) =
      μ (generalPathStoppedEndpointEvent X T A (b 0)) *
        (∏ j : Fin m, K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)) := by
  classical
  let leftSlice := fun t => generalPathStoppedSliceSuffixEvent X T A t m b
  let rightSlice := fun t => generalPathStoppedSliceEndpoint X T A t (b 0)
  have hSlice (t : ℕ) : μ (leftSlice t) = μ (rightSlice t) *
      (∏ j : Fin m, K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)) :=
    generalPathStoppedSlice_suffix_eq_endpoint_mul X hXcoord hX μ μpath ν hν K hK
      default hLaw hPathLaw T hT A hA t m b
  have hLeftDisjoint : Pairwise (Function.onFun Disjoint leftSlice) := by
    intro t u htu
    change Disjoint (leftSlice t) (leftSlice u)
    rw [Set.disjoint_left]
    intro ω hωt hωu
    have ht : T ω = (t : WithTop ℕ) := hωt.1.2
    have hu : T ω = (u : WithTop ℕ) := hωu.1.2
    apply htu
    exact WithTop.coe_injective (ht.symm.trans hu)
  have hRightDisjoint : Pairwise (Function.onFun Disjoint rightSlice) := by
    intro t u htu
    change Disjoint (rightSlice t) (rightSlice u)
    rw [Set.disjoint_left]
    intro ω hωt hωu
    have ht : T ω = (t : WithTop ℕ) := hωt.1.2
    have hu : T ω = (u : WithTop ℕ) := hωu.1.2
    apply htu
    exact WithTop.coe_injective (ht.symm.trans hu)
  have hAambient : MeasurableSet A := hT.measurableSpace_le _ hA
  have hASliceMeas (t : ℕ) : MeasurableSet (A ∩
      {ω | T ω = (t : WithTop ℕ)}) :=
    MeasurableSet.inter hAambient
      ((generalPathNaturalFiltration X hXcoord).le t _ (hT.measurableSet_eq t))
  have hLeftMeas (t : ℕ) : MeasurableSet (leftSlice t) := by
    apply MeasurableSet.inter (hASliceMeas t)
    have hSeg : Measurable (generalPathSuffixSegment X t m : Ω → Fin (m + 1) → E) :=
      measurable_pi_iff.mpr fun j => hXcoord (t + j.val)
    exact (measurableSet_singleton b).preimage hSeg
  have hRightMeas (t : ℕ) : MeasurableSet (rightSlice t) := by
    apply MeasurableSet.inter (hASliceMeas t)
    exact (measurableSet_singleton (b 0)).preimage (hXcoord t)
  rw [generalPathStoppedSuffixEvent, generalPathStoppedEndpointEvent]
  rw [measure_iUnion hLeftDisjoint hLeftMeas,
    measure_iUnion hRightDisjoint hRightMeas]
  change (∑' t, μ (leftSlice t)) = (∑' t, μ (rightSlice t)) * _
  calc
    (∑' t, μ (leftSlice t)) =
        ∑' t, μ (rightSlice t) *
          (∏ j : Fin m, K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)) :=
      tsum_congr hSlice
    _ = (∑' t, μ (rightSlice t)) *
          (∏ j : Fin m, K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)) := by
      rw [← ENNReal.tsum_mul_right]

end ProSto.Markov
