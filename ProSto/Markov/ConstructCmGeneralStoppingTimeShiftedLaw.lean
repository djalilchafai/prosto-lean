import ProSto.Markov.ConstructCmStoppedEndpointMeasurable
import ProSto.Markov.ConstructCmPrefixToFiniteCoordinateMarginal
import ProSto.Markov.ConstructCmFiniteDimensionalLawExt

/-!
# The stopped path law on a finite endpoint slice

Source: `ch-markov.tex:634–649`. This composes the general finite-suffix
identity with the event `{T<∞, X_T=x}`. It first derives the image-law
identity on prefix atoms, including zero mass for atoms starting away from
`x`, then uses the audited finite-coordinate reindexing and cylinder
uniqueness lemmas. No Markov property is assumed: the input path law is the
canonical law built by `construct-cm`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- Restrict the canonical chain law to the stopped past and the event that
the finite stopping time ends at `x`. -/
def constructCmStoppedAtEndpoint (T : (ℕ → E) → WithTop ℕ)
    (A : Set (ℕ → E)) (x : E) : Set (ℕ → E) :=
  A ∩ constructCmFiniteStoppedEndpoint T x

/-- On every finite prefix atom, the stopped shifted image measure is the
stopped-past mass times the path-law atom started at `x`. This is exactly the
source conditioning identity on finite cylinders, before normalizing. -/
theorem constructCmGeneralStoppingTime_shiftedPrefixAtom
    (ν : E → ℝ≥0∞) (hν : ∑' y, ν y = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ y, ∑' z, K y z = 1)
    (default x : E) (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (A : Set (ℕ → E)) (hA : MeasurableSet[hT.measurableSpace] A)
    (n : ℕ) (b : Fin (n + 1) → E) :
    (Measure.map (constructCmRandomTimeShift T x)
      ((ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default).restrict
        (constructCmStoppedAtEndpoint T A x)))
      (constructCmPrefixAtom n b) =
    (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
      (constructCmStoppedAtEndpoint T A x) *
      (ProSto.Poisson.nonExplosionConstructCmPathLaw
        (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
        K hK default) (constructCmPrefixAtom n b) := by
  classical
  let μ := ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
  let Hx := constructCmStoppedAtEndpoint T A x
  let shift := constructCmRandomTimeShift T x
  let δlaw := ProSto.Poisson.nonExplosionConstructCmPathLaw
    (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x) K hK default
  have hEndpointMeas : MeasurableSet[hT.measurableSpace]
      (constructCmFiniteStoppedEndpoint T x) :=
    measurableSet_constructCmFiniteStoppedEndpoint T hT x
  have hA' : MeasurableSet[hT.measurableSpace] Hx := by
    exact hA.inter hEndpointMeas
  have hShift : Measurable shift := measurable_constructCmRandomTimeShift T hT x
  have hPrefixMeas : MeasurableSet (constructCmPrefixAtom n b) := by
    have hSet : constructCmPrefixAtom n b =
        (ProSto.Poisson.nonExplosionPathPrefixE (E := E) n) ⁻¹' {b} := by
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
      (ProSto.Poisson.measurable_nonExplosionPathPrefixE (E := E) n)
  have hShiftEventMeas : MeasurableSet (shift ⁻¹' constructCmPrefixAtom n b) :=
    hPrefixMeas.preimage hShift
  have hAtomMeas (n' : ℕ) (c : Fin (n' + 1) → E) :
      MeasurableSet (constructCmPrefixAtom n' c) := by
    have hSet : constructCmPrefixAtom n' c =
        (ProSto.Poisson.nonExplosionPathPrefixE (E := E) n') ⁻¹' {c} := by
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
    exact (measurableSet_singleton c).preimage
      (ProSto.Poisson.measurable_nonExplosionPathPrefixE (E := E) n')
  have hShiftAtomMeas (n' : ℕ) (c : Fin (n' + 1) → E) :
      MeasurableSet (shift ⁻¹' constructCmPrefixAtom n' c) :=
    (hAtomMeas n' c).preimage hShift
  have hLawPrefix (n' : ℕ) (c : Fin (n' + 1) → E) :
      δlaw (constructCmPrefixAtom n' c) =
      constructCmEFinitePathWeight (constructCmPointInitialLaw x) K n' c := by
    rw [show constructCmPrefixAtom n' c =
        (ProSto.Poisson.nonExplosionPathPrefixE (E := E) n') ⁻¹' {c} by
          ext ω
          simp only [constructCmPrefixAtom,
            ProSto.Poisson.nonExplosionPathPrefixE, Set.mem_ofPred_eq,
            Set.mem_preimage, Set.mem_singleton_iff]
          constructor
          · intro h
            funext j
            exact h j
          · intro h j
            exact congrFun h j]
    rw [← Measure.map_apply
      (ProSto.Poisson.measurable_nonExplosionPathPrefixE (E := E) n')
      (measurableSet_singleton c)]
    exact ProSto.Poisson.nonExplosionConstructCmPathLaw_prefix_cylinder
      (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
      K hK default n' c
  have hStartEvent : Hx ⊆ {ω | shift ω 0 = x} := by
    intro ω hω
    exact hω.2.2
  have hEmptyPrefix : ∀ n' (c : Fin (n' + 1) → E), c 0 ≠ x →
      Hx ∩ shift ⁻¹' constructCmPrefixAtom n' c = ∅ := by
    intro n' c hb
    ext ω
    constructor
    · rintro ⟨hHx, hPrefix⟩
      have hStart := hStartEvent hHx
      have hZero : shift ω 0 = c 0 := by
        change ∀ j : Fin (n' + 1), shift ω j.val = c j at hPrefix
        exact hPrefix ⟨0, by omega⟩
      exact (hb (hZero.symm.trans hStart)).elim
    · intro hFalse
      exact hFalse.elim
  have hPrefixImage : ∀ n' (c : Fin (n' + 1) → E),
      (Measure.map shift (μ.restrict Hx)) (constructCmPrefixAtom n' c) =
        μ Hx * δlaw (constructCmPrefixAtom n' c) := by
    intro n' c
    by_cases hcx : c 0 = x
    · have hGeneral := constructCmGeneralStoppingTime_suffixCylinder
        ν hν K hK default T hT Hx hA' n' c
      have hStoppedPast : constructCmFiniteStoppedPast T Hx = Hx := by
        ext ω
        constructor
        · exact And.left
        · intro hω
          exact ⟨hω, hω.2.1⟩
      have hEndpointFactor :
          Hx ∩ {ω | constructCmRandomTimeShift T (c 0) ω 0 = c 0} = Hx := by
        ext ω
        constructor
        · exact And.left
        · intro hω
          have hx := hStartEvent hω
          rw [hcx]
          exact ⟨hω, hx⟩
      have hShiftEventEq : constructCmStoppedShiftSuffixEvent T Hx n' c =
          Hx ∩ shift ⁻¹' constructCmPrefixAtom n' c := by
        unfold constructCmStoppedShiftSuffixEvent
        rw [hStoppedPast]
        simp [shift, hcx]
      rw [hShiftEventEq, hStoppedPast, hEndpointFactor] at hGeneral
      have hFactor : μ (Hx ∩ shift ⁻¹' constructCmPrefixAtom n' c) =
          μ Hx * (∏ j : Fin n', K (c ⟨j.val, by omega⟩)
            (c ⟨j.val + 1, by omega⟩)) := by
        simpa [μ] using hGeneral
      have hImageEq :
          (Measure.map shift (μ.restrict Hx)) (constructCmPrefixAtom n' c) =
            μ (Hx ∩ shift ⁻¹' constructCmPrefixAtom n' c) := by
        rw [Measure.map_apply hShift (hAtomMeas n' c)]
        rw [Measure.restrict_apply (hShiftAtomMeas n' c)]
        rw [Set.inter_comm]
      rw [hImageEq, hFactor]
      have hLaw : δlaw (constructCmPrefixAtom n' c) =
          (∏ j : Fin n', K (c ⟨j.val, by omega⟩) (c ⟨j.val + 1, by omega⟩)) := by
        rw [hLawPrefix n' c]
        simp [constructCmEFinitePathWeight, constructCmPointInitialLaw, hcx]
      rw [hLaw]
    · have hEmpty := hEmptyPrefix n' c hcx
      have hZeroImage :
          (Measure.map shift (μ.restrict Hx)) (constructCmPrefixAtom n' c) = 0 := by
        rw [Measure.map_apply hShift (hAtomMeas n' c)]
        rw [Measure.restrict_apply (hShiftAtomMeas n' c)]
        rw [Set.inter_comm, hEmpty]
        simp
      rw [hZeroImage]
      rw [hLawPrefix n' c]
      simp [constructCmEFinitePathWeight, constructCmPointInitialLaw, hcx]
  simpa [μ, Hx, shift, δlaw, constructCmStoppedAtEndpoint] using
    hPrefixImage n b

/-- The stopped shifted image has the same finite-coordinate marginals as
the stopped-event mass times the canonical law started at `x`. This is the
reindexing from contiguous prefix atoms to arbitrary finite coordinate sets.
-/
theorem constructCmGeneralStoppingTime_shiftedFiniteCoordinateLaw
    (ν : E → ℝ≥0∞) (hν : ∑' y, ν y = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ y, ∑' z, K y z = 1)
    (default x : E) (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (A : Set (ℕ → E)) (hA : MeasurableSet[hT.measurableSpace] A)
    (s : Finset ℕ) :
    ((Measure.map (constructCmRandomTimeShift T x)
      ((ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default).restrict
        (constructCmStoppedAtEndpoint T A x))).map (Finset.restrict s)) =
      Measure.map (Finset.restrict s)
        ((ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
          (constructCmStoppedAtEndpoint T A x)) •
          (ProSto.Poisson.nonExplosionConstructCmPathLaw
            (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
            K hK default)) := by
  let μ := ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
  let Hx := constructCmStoppedAtEndpoint T A x
  let shift := constructCmRandomTimeShift T x
  let δlaw := ProSto.Poisson.nonExplosionConstructCmPathLaw
    (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x) K hK default
  have hPrefix : ∀ n (b : Fin (n + 1) → E),
      (Measure.map shift (μ.restrict Hx)) (constructCmPrefixAtom n b) =
        (μ Hx • δlaw) (constructCmPrefixAtom n b) := by
    intro n b
    simpa [smul_apply] using
      (constructCmGeneralStoppingTime_shiftedPrefixAtom ν hν K hK default x
        T hT A hA n b)
  have hMarginals := map_finiteCoordinates_eq_of_prefixAtom_eq
    (Measure.map shift (μ.restrict Hx)) (μ Hx • δlaw) s hPrefix
  simpa [μ, Hx, shift, δlaw, constructCmStoppedAtEndpoint] using hMarginals

/-- Equality of the entire stopped shifted path measure with the scalarized
canonical path law started at `x`. This is the π-system extension from the
source's finite-cylinder calculation to the full path σ-algebra. -/
theorem constructCmGeneralStoppingTime_shiftedPathMeasure
    (ν : E → ℝ≥0∞) (hν : ∑' y, ν y = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ y, ∑' z, K y z = 1)
    (default x : E) (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (A : Set (ℕ → E)) (hA : MeasurableSet[hT.measurableSpace] A) :
    Measure.map (constructCmRandomTimeShift T x)
      ((ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default).restrict
        (constructCmStoppedAtEndpoint T A x)) =
      (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
        (constructCmStoppedAtEndpoint T A x)) •
        (ProSto.Poisson.nonExplosionConstructCmPathLaw
          (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
          K hK default) := by
  let μ := ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
  let Hx := constructCmStoppedAtEndpoint T A x
  let shift := constructCmRandomTimeShift T x
  let δlaw := ProSto.Poisson.nonExplosionConstructCmPathLaw
    (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x) K hK default
  have hShift : Measurable shift := measurable_constructCmRandomTimeShift T hT x
  have hTotal : (Measure.map shift (μ.restrict Hx)) Set.univ = μ Hx := by
    rw [Measure.map_apply hShift MeasurableSet.univ]
    rw [Measure.restrict_apply
      (MeasurableSet.preimage MeasurableSet.univ hShift)]
    simp
  have hFinite : (Measure.map shift (μ.restrict Hx)) Set.univ ≠ ⊤ := by
    rw [hTotal]
    have hMassBound : μ Hx ≤ 1 := by
      calc
        μ Hx ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    exact ne_of_lt (lt_of_le_of_lt hMassBound (by norm_num))
  have hMarginal : ∀ s : Finset ℕ,
      ((Measure.map shift (μ.restrict Hx)).map (Finset.restrict s)) =
        Measure.map (Finset.restrict s) (μ Hx • δlaw) := by
    intro s
    exact map_finiteCoordinates_eq_of_prefixAtom_eq
      (Measure.map shift (μ.restrict Hx)) (μ Hx • δlaw) s (by
        intro n b
        simpa [smul_apply] using
          (constructCmGeneralStoppingTime_shiftedPrefixAtom ν hν K hK default x
            T hT A hA n b))
  have hPath := pathMeasure_eq_of_all_finiteCoordinate_marginals
    (Measure.map shift (μ.restrict Hx)) (μ Hx • δlaw) hFinite hMarginal
  simpa [μ, Hx, shift, δlaw, constructCmStoppedAtEndpoint] using hPath

end ProSto.Markov
