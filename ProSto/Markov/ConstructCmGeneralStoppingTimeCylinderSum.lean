import ProSto.Markov.ConstructCmSelectedPrefixSuffixCylinder
import ProSto.Markov.ConstructCmRandomShiftMeasurable
import ProSto.Markov.ConstructCmFirstReturnSuffixImagePrefix

/-!
# Summing the finite suffix-cylinder identity over an arbitrary stopping time

Source: `ch-markov.tex:634–649`. For the canonical `construct-cm` path law,
this module uses the measurable sections `A ∩ {T=t}` supplied by the natural
filtration theorem, applies the deterministic-time selected-prefix cylinder
calculation on every fiber, and sums the disjoint fibers. No first-return
contract is used. The result is the unnormalised weak-Markov identity for a
finite suffix cylinder on `{T<∞}`; normalization and arbitrary Borel suffix
events are separate steps.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
  [Countable E]

/-- The event that the stopping time is finite, the stopped event `A` holds,
and the shifted path begins with the prescribed finite suffix. -/
def constructCmStoppedShiftSuffixEvent (T : (ℕ → E) → WithTop ℕ)
    (A : Set (ℕ → E)) (m : ℕ) (b : Fin (m + 1) → E) : Set (ℕ → E) :=
  constructCmFiniteStoppedPast T A ∩
    (constructCmRandomTimeShift T (b 0)) ⁻¹' (constructCmPrefixAtom m b)

/-- The finite-time slice of the random-shift cylinder is precisely the
selected-prefix/suffix event from the deterministic-time calculation. -/
theorem constructCmStoppedShiftSuffixEvent_slice
    (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (A : Set (ℕ → E)) (hA : MeasurableSet[hT.measurableSpace] A)
    (t m : ℕ) (b : Fin (m + 1) → E) :
    constructCmStoppedShiftSuffixEvent T A m b ∩
        {ω | T ω = (t : WithTop ℕ)} =
      constructCmSelectedPrefixSuffixEvent t m
        (Classical.choose (constructCmStoppedEvent_section
          (E := E) T hT A hA t)) b := by
  classical
  let C := Classical.choose (constructCmStoppedEvent_section
    (E := E) T hT A hA t)
  have hSection := Classical.choose_spec (constructCmStoppedEvent_section
    (E := E) T hT A hA t)
  have hC : MeasurableSet C := hSection.1
  have hEq : (ProSto.Poisson.nonExplosionPathPrefixE (E := E) t) ⁻¹' C =
      A ∩ {ω | T ω = (t : WithTop ℕ)} := hSection.2
  ext ω
  constructor
  · rintro ⟨⟨⟨hAω, hFinite⟩, hShift⟩, hTime⟩
    have hTime' : T ω = (t : WithTop ℕ) := hTime
    have hPrefixC : ProSto.Poisson.nonExplosionPathPrefixE t ω ∈ C := by
      change ω ∈ (ProSto.Poisson.nonExplosionPathPrefixE t) ⁻¹' C
      rw [hEq]
      exact ⟨hAω, hTime'⟩
    have hTval := hTime'
    have hSuffix : constructCmPathSuffixSegment t m ω = b := by
      funext j
      have hj := hShift j
      simpa [constructCmRandomTimeShift, hTval,
        constructCmPathSuffixSegment] using hj
    exact ⟨hPrefixC, hSuffix⟩
  · intro hSelected
    change ProSto.Poisson.nonExplosionPathPrefixE t ω ∈ C ∧
      constructCmPathSuffixSegment t m ω = b at hSelected
    have hBoth : ω ∈ A ∧ T ω = (t : WithTop ℕ) := by
      have h := hSelected.1
      change ω ∈ (ProSto.Poisson.nonExplosionPathPrefixE t) ⁻¹' C at h
      rw [hEq] at h
      exact h
    refine ⟨⟨⟨hBoth.1, ?_⟩, ?_⟩, hBoth.2⟩
    · change T ω ≠ ⊤
      rw [hBoth.2]
      exact WithTop.coe_ne_top
    · intro j
      have hj := congrFun hSelected.2 j
      simpa [constructCmPathSuffixSegment, constructCmRandomTimeShift,
        hBoth.2] using hj

/-- The finite-time slice of the shifted endpoint event is the prefix event
whose last coordinate equals the first suffix state. -/
theorem constructCmStoppedShiftEndpointEvent_slice
    (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (A : Set (ℕ → E)) (hA : MeasurableSet[hT.measurableSpace] A)
    (t : ℕ) (y : E) :
    (constructCmFiniteStoppedPast T A ∩
      {ω | constructCmRandomTimeShift T y ω 0 = y}) ∩
        {ω | T ω = (t : WithTop ℕ)} =
      {ω | ProSto.Poisson.nonExplosionPathPrefixE t ω ∈
          Classical.choose (constructCmStoppedEvent_section
            (E := E) T hT A hA t) ∧ ω t = y} := by
  classical
  let C := Classical.choose (constructCmStoppedEvent_section
    (E := E) T hT A hA t)
  have hSection := Classical.choose_spec (constructCmStoppedEvent_section
    (E := E) T hT A hA t)
  have hEq : (ProSto.Poisson.nonExplosionPathPrefixE (E := E) t) ⁻¹' C =
      A ∩ {ω | T ω = (t : WithTop ℕ)} := hSection.2
  ext ω
  constructor
  · rintro ⟨⟨⟨hAω, _hFinite⟩, hStart⟩, hTime⟩
    have hTval : T ω = (t : WithTop ℕ) := hTime
    refine ⟨?_, ?_⟩
    · change ω ∈ (ProSto.Poisson.nonExplosionPathPrefixE t) ⁻¹' C
      rw [hEq]
      exact ⟨hAω, hTime⟩
    · change constructCmRandomTimeShift T y ω 0 = y at hStart
      simpa [constructCmRandomTimeShift, hTval] using hStart
  · rintro ⟨hC, hAt⟩
    change ω ∈ (ProSto.Poisson.nonExplosionPathPrefixE t) ⁻¹' C at hC
    rw [hEq] at hC
    rcases hC with ⟨hAω, hTime⟩
    change T ω = (t : WithTop ℕ) at hTime
    refine ⟨⟨⟨hAω, ?_⟩, ?_⟩, hTime⟩
    · change T ω ≠ ⊤
      rw [hTime]
      exact WithTop.coe_ne_top
    · simpa [constructCmRandomTimeShift, hTime] using hAt

/-- Unnormalised weak-Markov identity for a finite suffix cylinder at an
arbitrary stopping time on the canonical chain path space. The event `A` is
measurable at `T`; the right side conditions only on the finite stopping-time
event and the state at `T`. -/
theorem constructCmGeneralStoppingTime_suffixCylinder
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (default : E) (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (A : Set (ℕ → E)) (hA : MeasurableSet[hT.measurableSpace] A)
    (m : ℕ) (b : Fin (m + 1) → E) :
    (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
      (constructCmStoppedShiftSuffixEvent T A m b) =
      (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
        (constructCmFiniteStoppedPast T A ∩
          {ω | constructCmRandomTimeShift T (b 0) ω 0 = b 0}) *
        (∏ j : Fin m, K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)) := by
  classical
  let μ := ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
  let H := constructCmFiniteStoppedPast T A
  let shift := constructCmRandomTimeShift T (b 0)
  let suffixFactor :=
    ∏ j : Fin m, K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)
  let slice (t : ℕ) :=
    H ∩ shift ⁻¹' constructCmPrefixAtom m b ∩ {ω | T ω = (t : WithTop ℕ)}
  let endpointSlice (t : ℕ) :=
    (H ∩ {ω | shift ω 0 = b 0}) ∩ {ω | T ω = (t : WithTop ℕ)}
  let C (t : ℕ) := Classical.choose (constructCmStoppedEvent_section
    (E := E) T hT A hA t)
  let prefixMass (t : ℕ) :=
    ∑' a : {a : Fin (t + 1) → E // a ∈ C t ∧ a (Fin.last t) = b 0},
      constructCmEFinitePathWeight ν K t a.val
  have hSections (t : ℕ) : MeasurableSet (C t) ∧
      (ProSto.Poisson.nonExplosionPathPrefixE (E := E) t) ⁻¹' C t =
        A ∩ {ω | T ω = (t : WithTop ℕ)} :=
    Classical.choose_spec (constructCmStoppedEvent_section
      (E := E) T hT A hA t)
  have hSliceEq (t : ℕ) :
      slice t = constructCmSelectedPrefixSuffixEvent t m (C t) b := by
    rw [show slice t = constructCmStoppedShiftSuffixEvent T A m b ∩
        {ω | T ω = (t : WithTop ℕ)} by
          rfl]
    exact constructCmStoppedShiftSuffixEvent_slice T hT A hA t m b
  have hEndSliceEq (t : ℕ) : endpointSlice t =
      {ω | ProSto.Poisson.nonExplosionPathPrefixE t ω ∈ C t ∧ ω t = b 0} := by
    simpa [endpointSlice, H, shift, C] using
      (constructCmStoppedShiftEndpointEvent_slice T hT A hA t (b 0))
  have hShiftMeas : Measurable shift :=
    measurable_constructCmRandomTimeShift T hT (b 0)
  have hPrefixMeas : MeasurableSet (constructCmPrefixAtom m b) := by
    have hSet : constructCmPrefixAtom m b =
        (ProSto.Poisson.nonExplosionPathPrefixE (E := E) m) ⁻¹' {b} := by
      ext ω
      simp only [constructCmPrefixAtom,
        ProSto.Poisson.nonExplosionPathPrefixE, Set.mem_ofPred_eq,
        Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        funext j
        exact h j
      · intro h j
        exact congrFun h j
    rw [hSet]
    exact (measurableSet_singleton b).preimage
      (ProSto.Poisson.measurable_nonExplosionPathPrefixE (E := E) m)
  have hHMeas : MeasurableSet H :=
    measurableSet_constructCmFiniteStoppedPast T hT A hA
  have hEventMeas : MeasurableSet (H ∩ shift ⁻¹' constructCmPrefixAtom m b) :=
    MeasurableSet.inter hHMeas (hPrefixMeas.preimage hShiftMeas)
  have hSliceMeas (t : ℕ) : MeasurableSet (slice t) := by
    apply MeasurableSet.inter hEventMeas
    exact (constructCmNaturalPathFiltration (E := E)).le t _
      (hT.measurableSet_eq t)
  have hSlicesDisjoint : Pairwise (Function.onFun Disjoint slice) := by
    intro t u htu
    change Disjoint (slice t) (slice u)
    rw [Set.disjoint_left]
    intro ω hωt hωu
    have ht : T ω = (t : WithTop ℕ) := hωt.2
    have hu : T ω = (u : WithTop ℕ) := hωu.2
    apply htu
    exact WithTop.coe_injective (ht.symm.trans hu)
  have hSliceUnion : H ∩ shift ⁻¹' constructCmPrefixAtom m b =
      ⋃ t : ℕ, slice t := by
    ext ω
    constructor
    · rintro ⟨hH, hShift⟩
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hH.2
      refine Set.mem_iUnion.mpr ⟨t, ?_⟩
      exact ⟨⟨hH, hShift⟩, ht.symm⟩
    · intro hω
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hω
      exact ⟨ht.1.1, ht.1.2⟩
  have hEndMeas : MeasurableSet (H ∩ {ω | shift ω 0 = b 0}) := by
    apply MeasurableSet.inter hHMeas
    exact (measurableSet_singleton (b 0)).preimage
      ((measurable_pi_apply 0).comp hShiftMeas)
  have hEndSliceMeas (t : ℕ) : MeasurableSet (endpointSlice t) := by
    apply MeasurableSet.inter hEndMeas
    exact (constructCmNaturalPathFiltration (E := E)).le t _
      (hT.measurableSet_eq t)
  have hEndSlicesDisjoint :
      Pairwise (Function.onFun Disjoint endpointSlice) := by
    intro t u htu
    change Disjoint (endpointSlice t) (endpointSlice u)
    rw [Set.disjoint_left]
    intro ω hωt hωu
    have ht : T ω = (t : WithTop ℕ) := hωt.2
    have hu : T ω = (u : WithTop ℕ) := hωu.2
    apply htu
    exact WithTop.coe_injective (ht.symm.trans hu)
  have hEndSliceUnion : H ∩ {ω | shift ω 0 = b 0} =
      ⋃ t : ℕ, endpointSlice t := by
    ext ω
    constructor
    · rintro ⟨hH, hEnd⟩
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hH.2
      exact Set.mem_iUnion.mpr ⟨t, ⟨⟨hH, hEnd⟩, ht.symm⟩⟩
    · intro hω
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hω
      exact ⟨ht.1.1, ht.1.2⟩
  have hSuffixSlice (t : ℕ) :
      μ (slice t) = prefixMass t * suffixFactor := by
    rw [hSliceEq t]
    simpa [μ, prefixMass, suffixFactor, C] using
      (constructCmPathLaw_selectedPrefix_suffix_cylinder ν hν K hK default
        t m (C t) (hSections t).1 b)
  have hEndpointSlice (t : ℕ) :
      μ (endpointSlice t) = prefixMass t := by
    rw [hEndSliceEq t]
    have hZeroSet : constructCmSelectedPrefixSuffixEvent t 0 (C t)
        (fun _ : Fin 1 => b 0) =
          {ω | ProSto.Poisson.nonExplosionPathPrefixE t ω ∈ C t ∧ ω t = b 0} := by
      ext ω
      constructor
      · rintro ⟨hC, hSuffix⟩
        refine ⟨hC, ?_⟩
        have h0 := congrFun hSuffix (⟨0, by omega⟩ : Fin 1)
        simpa [constructCmPathSuffixSegment] using h0
      · rintro ⟨hC, hAt⟩
        refine ⟨hC, ?_⟩
        funext j
        have hj : j = (⟨0, by omega⟩ : Fin 1) := Fin.ext (by omega)
        subst j
        simpa [constructCmPathSuffixSegment] using hAt
    rw [← hZeroSet]
    simpa [prefixMass, suffixFactor] using
      (constructCmPathLaw_selectedPrefix_suffix_cylinder ν hν K hK default
        t 0 (C t) (hSections t).1 (fun _ : Fin 1 => b 0))
  calc
    μ (H ∩ shift ⁻¹' constructCmPrefixAtom m b) =
        ∑' t : ℕ, μ (slice t) := by
          rw [hSliceUnion]
          exact measure_iUnion hSlicesDisjoint hSliceMeas
    _ = (∑' t : ℕ, prefixMass t) * suffixFactor := by
          rw [show (∑' t : ℕ, μ (slice t)) =
              ∑' t : ℕ, prefixMass t * suffixFactor by
                apply tsum_congr
                intro t
                exact hSuffixSlice t]
          rw [← ENNReal.tsum_mul_right]
    _ = μ (H ∩ {ω | shift ω 0 = b 0}) * suffixFactor := by
          congr 1
          calc
            (∑' t : ℕ, prefixMass t) = ∑' t : ℕ, μ (endpointSlice t) := by
              apply tsum_congr
              intro t
              exact (hEndpointSlice t).symm
            _ = μ (H ∩ {ω | shift ω 0 = b 0}) := by
              rw [hEndSliceUnion]
              exact (measure_iUnion hEndSlicesDisjoint hEndSliceMeas).symm

end ProSto.Markov
