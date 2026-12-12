import ProSto.Markov.ConstructCmRandomShiftMeasurable
import ProSto.Markov.ConstructCmFirstReturnSuffixAllTimes
import ProSto.Markov.ConstructCmPrefixToFiniteCoordinateMarginal

/-!
# Prefix atoms of the path shifted at a first-return time

Source: `ch-markov.tex:634–649`. This is the next bridge after the finite-time
suffix sum: it identifies the image measure of the finite stopped event under
the measurable random shift on each contiguous prefix atom. The initial law
of the post-return path is the point mass at `x`; the prefix-atom equality is
derived from the audited `ConstructCmFirstReturnSuffixAllTimes` formula and
the first-return contract, not assumed.

The extension from these prefix atoms to all finite-coordinate marginals and
then to the full path law is carried by the separate reindexing/π-system
modules.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- The initial distribution concentrated at the return state `x`. -/
noncomputable def constructCmPointInitialLaw (x : E) : E → ℝ≥0∞ := by
  classical
  exact fun y => if y = x then 1 else 0

theorem constructCmPointInitialLaw_sum (x : E) :
    ∑' y, constructCmPointInitialLaw x y = 1 := by
  classical
  rw [tsum_eq_single x]
  · simp [constructCmPointInitialLaw]
  · intro y hy
    simp [constructCmPointInitialLaw, hy]

/-- The finite event on which the stopped past is observed and the return time
is finite. -/
def constructCmFiniteStoppedPast (T : (ℕ → E) → WithTop ℕ) (A : Set (ℕ → E)) :
    Set (ℕ → E) := A ∩ {ω | T ω ≠ ⊤}

/-- The stopped past with finite time is measurable under the canonical path
law filtration. -/
theorem measurableSet_constructCmFiniteStoppedPast
    (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (A : Set (ℕ → E)) (hA : MeasurableSet[hT.measurableSpace] A) :
    MeasurableSet (constructCmFiniteStoppedPast T A) := by
  unfold constructCmFiniteStoppedPast
  apply MeasurableSet.inter (hT.measurableSpace_le _ hA)
  rw [show {ω | T ω ≠ ⊤} = ⋃ t : ℕ, {ω | T ω = (t : WithTop ℕ)} by
    ext ω
    constructor
    · intro h
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
      exact Set.mem_iUnion.mpr ⟨t, ht.symm⟩
    · intro h
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp h
      change T ω ≠ ⊤
      change T ω = (t : WithTop ℕ) at ht
      rw [ht]
      exact WithTop.coe_ne_top]
  exact MeasurableSet.iUnion fun t =>
    (constructCmNaturalPathFiltration (E := E)).le t _ (hT.measurableSet_eq t)

/-- On the finite stopped-past measure, the first coordinate of the shifted
path is the return state almost surely. This is where the explicit
`FirstReturnTimeAt` contract enters the random-shift construction. -/
theorem constructCmRandomTimeShift_start_ae
    (ν : E → ℝ≥0∞) (hν : ∑' y, ν y = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ y, ∑' z, K y z = 1)
    (default x : E) (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (A : Set (ℕ → E)) (hA : MeasurableSet[hT.measurableSpace] A)
    (hFirst : ∀ᵐ ω ∂(ProSto.Poisson.nonExplosionConstructCmPathLaw
      ν hν K hK default),
      FirstReturnTimeAt (fun n ω => ω n) x
        (fun ω => optionNatOfWithTop (T ω)) ω) :
    ∀ᵐ ω ∂(ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default).restrict
      (constructCmFiniteStoppedPast T A),
      constructCmRandomTimeShift T x ω 0 = x := by
  classical
  let μ := ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
  let H := constructCmFiniteStoppedPast T A
  rw [ae_restrict_iff' (measurableSet_constructCmFiniteStoppedPast T hT A hA)]
  filter_upwards [hFirst] with ω hgood hH
  change ω ∈ A ∧ T ω ≠ ⊤ at hH
  rcases hH with ⟨_, hfinite⟩
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfinite
  have hTval : T ω = (t : WithTop ℕ) := ht.symm
  rcases hgood with ⟨_, hReturn⟩
  have hAtReturn : ω t = x := by
    simp [optionNatOfWithTop, hTval] at hReturn
    exact hReturn.2.1
  simpa [constructCmRandomTimeShift, hTval] using hAtReturn

/-- Total stopped-prefix mass, the common factor in the source's suffix
cylinder identity. The sections are the ones derived from `A∈F_T`. -/
noncomputable def constructCmStoppedPrefixMass
    (ν : E → ℝ≥0∞) (K : E → E → ℝ≥0∞)
    (x : E) (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (A : Set (ℕ → E)) (hA : MeasurableSet[hT.measurableSpace] A) : ℝ≥0∞ :=
  ∑' t : ℕ,
    ∑' a : {a : FirstReturnPrefixSlice x t // a.val ∈
        Classical.choose (constructCmStoppedEvent_section
          (E := E) T hT A hA t)},
      constructCmEFinitePathWeight ν K t a.val.val

/-- The random-shift prefix event, intersected with the finite stopped past,
is exactly the event summed in the audited all-times suffix formula. -/
theorem constructCmFiniteStoppedPast_shiftPrefix_eq_suffixEvent
    (x : E) (T : (ℕ → E) → WithTop ℕ)
    (A : Set (ℕ → E)) (n : ℕ) (b : Fin (n + 1) → E) :
    constructCmFiniteStoppedPast T A ∩
      (fun ω => constructCmRandomTimeShift T x ω) ⁻¹'
        (constructCmPrefixAtom n b) =
      constructCmStoppedFiniteSuffixEvent x T A n b := by
  classical
  ext ω
  constructor
  · rintro ⟨⟨hAω, hFinite⟩, hPrefix⟩
    have hTop : T ω ≠ ⊤ := hFinite
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hTop
    have hTval : T ω = (t : WithTop ℕ) := ht.symm
    refine Set.mem_iUnion.mpr ⟨t, ?_⟩
    refine ⟨hTval, hAω, ?_⟩
    have hPrefix' : ∀ j : Fin (n + 1),
        constructCmRandomTimeShift T x ω j.val = b j := hPrefix
    funext j
    have hj := hPrefix' j
    simpa [constructCmRandomTimeShift, hTval,
      constructCmPathSuffixSegment] using hj
  · intro hω
    rcases Set.mem_iUnion.mp hω with ⟨t, ht⟩
    rcases ht with ⟨hTval, hAω, hSuffix⟩
    refine ⟨⟨hAω, ?_⟩, ?_⟩
    · change T ω ≠ ⊤
      rw [hTval]
      exact WithTop.coe_ne_top
    · have hSuffix' : ∀ j : Fin (n + 1),
        constructCmPathSuffixSegment t n ω j = b j :=
        fun j => congrFun hSuffix j
      change ∀ j : Fin (n + 1),
        constructCmRandomTimeShift T x ω j.val = b j
      intro j
      have hj := hSuffix' j
      simpa [constructCmRandomTimeShift, hTval,
        constructCmPathSuffixSegment] using hj

/-- The image measure of the finite stopped past under the random shift has
the `construct-cm` prefix atom mass multiplied by the mass of that past. -/
theorem constructCmFirstReturnShift_map_prefixAtom
    (ν : E → ℝ≥0∞) (hν : ∑' y, ν y = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ y, ∑' z, K y z = 1)
    (default x : E) (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (A : Set (ℕ → E)) (hA : MeasurableSet[hT.measurableSpace] A)
    (hFirst : ∀ᵐ ω ∂(ProSto.Poisson.nonExplosionConstructCmPathLaw
      ν hν K hK default),
      FirstReturnTimeAt (fun n ω => ω n) x
        (fun ω => optionNatOfWithTop (T ω)) ω)
    (n : ℕ) (b : Fin (n + 1) → E) (hb : b 0 = x) :
    (Measure.map (constructCmRandomTimeShift T x)
      ((ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default).restrict
        (constructCmFiniteStoppedPast T A)))
      (constructCmPrefixAtom n b) =
    constructCmStoppedPrefixMass ν K x T hT A hA *
      (ProSto.Poisson.nonExplosionConstructCmPathLaw
        (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
        K hK default) (constructCmPrefixAtom n b) := by
  classical
  let μ := ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
  let shift := constructCmRandomTimeShift T x
  let H := constructCmFiniteStoppedPast T A
  have hShift : Measurable shift := measurable_constructCmRandomTimeShift T hT x
  have hProj : Measurable (ProSto.Poisson.nonExplosionPathPrefixE (E := E) n) :=
    ProSto.Poisson.measurable_nonExplosionPathPrefixE (E := E) n
  have hPrefixSet : constructCmPrefixAtom n b =
      (ProSto.Poisson.nonExplosionPathPrefixE (E := E) n) ⁻¹' {b} := by
    ext ω
    simp only [constructCmPrefixAtom, ProSto.Poisson.nonExplosionPathPrefixE,
      Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      funext j
      exact h j
    · intro h j
      exact congrFun h j
  have hPrefixMeas : MeasurableSet (constructCmPrefixAtom n b) := by
    rw [hPrefixSet]
    exact (measurableSet_singleton b :
      MeasurableSet ({b} : Set (Fin (n + 1) → E))).preimage hProj
  have hShiftEventMeas : MeasurableSet (shift ⁻¹' constructCmPrefixAtom n b) :=
    hPrefixMeas.preimage hShift
  have hHMeas : MeasurableSet H := by
    unfold H constructCmFiniteStoppedPast
    apply MeasurableSet.inter (hT.measurableSpace_le _ hA)
    rw [show {ω | T ω ≠ ⊤} = ⋃ t : ℕ, {ω | T ω = (t : WithTop ℕ)} by
      ext ω
      constructor
      · intro h
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp h
        exact Set.mem_iUnion.mpr ⟨t, ht.symm⟩
      · intro h
        obtain ⟨t, ht⟩ := Set.mem_iUnion.mp h
        change T ω ≠ ⊤
        change T ω = (t : WithTop ℕ) at ht
        rw [ht]
        exact WithTop.coe_ne_top]
    exact MeasurableSet.iUnion fun t =>
      (constructCmNaturalPathFiltration (E := E)).le t _ (hT.measurableSet_eq t)
  have hEventEq := constructCmFiniteStoppedPast_shiftPrefix_eq_suffixEvent
    x T A n b
  have hAllTimes := constructCmPathLaw_firstReturnSuffix_cylinder_stoppedEvent
    ν hν K hK default x T hT A hA hFirst n b hb
  rw [Measure.map_apply hShift hPrefixMeas,
    Measure.restrict_apply hShiftEventMeas]
  rw [show shift ⁻¹' constructCmPrefixAtom n b ∩ H =
      constructCmStoppedFiniteSuffixEvent x T A n b by
        rw [Set.inter_comm]
        exact hEventEq]
  rw [hAllTimes]
  rw [show constructCmStoppedPrefixMass ν K x T hT A hA =
      ∑' t : ℕ,
        ∑' a : {a : FirstReturnPrefixSlice x t // a.val ∈
            Classical.choose (constructCmStoppedEvent_section
              (E := E) T hT A hA t)},
          constructCmEFinitePathWeight ν K t a.val.val by rfl]
  rw [show
      (ProSto.Poisson.nonExplosionConstructCmPathLaw
        (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
        K hK default) (constructCmPrefixAtom n b) =
        constructCmEFinitePathWeight (constructCmPointInitialLaw x) K n b by
      rw [hPrefixSet, ← Measure.map_apply hProj
        (measurableSet_singleton b :
          MeasurableSet ({b} : Set (Fin (n + 1) → E)))]
      exact ProSto.Poisson.nonExplosionConstructCmPathLaw_prefix_cylinder
        (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
        K hK default n b]
  simp [constructCmEFinitePathWeight, constructCmPointInitialLaw, hb]

/-- The image-law prefix identity for every contiguous prefix atom. Atoms not
starting at `x` have zero mass by the first-return contract; atoms starting at
`x` are exactly the all-times cylinder formula. -/
theorem constructCmFirstReturnShift_map_prefixAtom_all
    (ν : E → ℝ≥0∞) (hν : ∑' y, ν y = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ y, ∑' z, K y z = 1)
    (default x : E) (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (A : Set (ℕ → E)) (hA : MeasurableSet[hT.measurableSpace] A)
    (hFirst : ∀ᵐ ω ∂(ProSto.Poisson.nonExplosionConstructCmPathLaw
      ν hν K hK default),
      FirstReturnTimeAt (fun n ω => ω n) x
        (fun ω => optionNatOfWithTop (T ω)) ω)
    (n : ℕ) (b : Fin (n + 1) → E) :
    (Measure.map (constructCmRandomTimeShift T x)
      ((ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default).restrict
        (constructCmFiniteStoppedPast T A)))
      (constructCmPrefixAtom n b) =
    constructCmStoppedPrefixMass ν K x T hT A hA *
      (ProSto.Poisson.nonExplosionConstructCmPathLaw
        (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
        K hK default) (constructCmPrefixAtom n b) := by
  classical
  have hProj : Measurable (ProSto.Poisson.nonExplosionPathPrefixE (E := E) n) :=
    ProSto.Poisson.measurable_nonExplosionPathPrefixE (E := E) n
  have hPrefixSet : constructCmPrefixAtom n b =
      (ProSto.Poisson.nonExplosionPathPrefixE (E := E) n) ⁻¹' {b} := by
    ext ω
    simp only [constructCmPrefixAtom, ProSto.Poisson.nonExplosionPathPrefixE,
      Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      funext j
      exact h j
    · intro h j
      exact congrFun h j
  by_cases hb : b 0 = x
  · exact constructCmFirstReturnShift_map_prefixAtom
      ν hν K hK default x T hT A hA hFirst n b hb
  · let μ := ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
    let shift := constructCmRandomTimeShift T x
    let H := constructCmFiniteStoppedPast T A
    have hStart := constructCmRandomTimeShift_start_ae
      ν hν K hK default x T hT A hA hFirst
    have hBad : (μ.restrict H) {ω | shift ω 0 ≠ x} = 0 := by
      rw [ae_iff] at hStart
      simpa [μ, H, shift, Set.mem_ofPred_eq] using hStart
    have hShift : Measurable shift := measurable_constructCmRandomTimeShift T hT x
    have hPrefixMeas : MeasurableSet (constructCmPrefixAtom n b) := by
      rw [hPrefixSet]
      exact (measurableSet_singleton b :
        MeasurableSet ({b} : Set (Fin (n + 1) → E))).preimage hProj
    have hSub : shift ⁻¹' constructCmPrefixAtom n b ⊆
        {ω | shift ω 0 ≠ x} := by
      intro ω hω
      change ∀ j : Fin (n + 1), shift ω j.val = b j at hω
      have hzero := hω ⟨0, by omega⟩
      change shift ω 0 ≠ x
      intro hx
      exact hb (hzero.symm.trans hx)
    have hImageZero :
        (Measure.map shift (μ.restrict H))
          (constructCmPrefixAtom n b) = 0 := by
      rw [Measure.map_apply hShift hPrefixMeas]
      exact measure_mono_null hSub hBad
    rw [hImageZero]
    have hLawAtom :
        (ProSto.Poisson.nonExplosionConstructCmPathLaw
          (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
          K hK default) (constructCmPrefixAtom n b) =
        constructCmEFinitePathWeight (constructCmPointInitialLaw x) K n b := by
      rw [hPrefixSet, ← Measure.map_apply hProj
        (measurableSet_singleton b :
          MeasurableSet ({b} : Set (Fin (n + 1) → E)))]
      exact ProSto.Poisson.nonExplosionConstructCmPathLaw_prefix_cylinder
        (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
        K hK default n b
    rw [hLawAtom]
    simp [constructCmEFinitePathWeight, constructCmPointInitialLaw, hb]

end ProSto.Markov
