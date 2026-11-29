import ProSto.Markov.ConstructCmGeneralSpaceShiftedPathLaw

/-!
# Full law of the endpoint-restricted random shift

This module composes the audited prefix-atom formula for a general stopped
process with the finite-coordinate reindexing and the cylinder uniqueness
theorem. The source proof (`ch-markov.tex:634–649`) identifies shifted laws
from finite cylinders; this file makes the intermediate measure extension
explicit. The event is restricted to finite stopping times ending at `x`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- Every finite-coordinate pushforward of the shifted, endpoint-restricted
measure is the corresponding pushforward of the canonical law started at `x`,
scaled by the mass of the restricting event. -/
theorem generalPathStoppedShift_map_finiteCoordinates
    (X : Ω → ℕ → E) (hXcoord : ∀ i, Measurable (fun ω => X ω i))
    (hX : Measurable X) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (μpath : Measure (ℕ → E)) (ν : E → ℝ≥0∞) (hν : ∑' y, ν y = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ y, ∑' z, K y z = 1)
    (default x : E) (hLaw : Measure.map X μ = μpath)
    (hPathLaw : μpath =
      ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
    (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (generalPathNaturalFiltration X hXcoord) T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (s : Finset ℕ) :
    (Measure.map (generalPathRandomTimeShift X T default)
      (μ.restrict (generalPathStoppedAtEndpoint X T A x))).map
        (Finset.restrict s) =
      μ (generalPathStoppedAtEndpoint X T A x) •
        (ProSto.Poisson.nonExplosionConstructCmPathLaw
          (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
          K hK default).map (Finset.restrict s) := by
  classical
  let H := generalPathStoppedAtEndpoint X T A x
  let shift := generalPathRandomTimeShift X T default
  let source := ProSto.Poisson.nonExplosionConstructCmPathLaw
    (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
    K hK default
  let shifted := Measure.map shift (μ.restrict H)
  have hSourcePrefix (n : ℕ) (b : Fin (n + 1) → E) :
      source (constructCmPrefixAtom n b) =
        constructCmEFinitePathWeight (constructCmPointInitialLaw x) K n b := by
    have hMap := ProSto.Poisson.nonExplosionConstructCmPathLaw_prefix_cylinder
      (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x) K hK
      default n b
    have hMeas := ProSto.Poisson.measurable_nonExplosionPathPrefixE (E := E) n
    have hAtom : constructCmPrefixAtom n b =
        (ProSto.Poisson.nonExplosionPathPrefixE (E := E) n) ⁻¹' {b} := by
      ext ω
      simp only [constructCmPrefixAtom, Set.mem_setOf_eq, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · intro h
        funext j
        exact h j
      · intro h j
        exact congrFun h j
    calc
      source (constructCmPrefixAtom n b) =
          (ProSto.Poisson.nonExplosionConstructCmPathLaw
            (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
            K hK default) (ProSto.Poisson.nonExplosionPathPrefixE n ⁻¹' {b}) := by
        rw [hAtom]
      _ = (ProSto.Poisson.nonExplosionConstructCmPathLaw
          (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
          K hK default).map (ProSto.Poisson.nonExplosionPathPrefixE n) {b} := by
        rw [Measure.map_apply hMeas (measurableSet_singleton b)]
      _ = _ := hMap
  have hPrefix : ∀ n (b : Fin (n + 1) → E),
      shifted (constructCmPrefixAtom n b) =
        μ H * source (constructCmPrefixAtom n b) := by
    intro n b
    have hImage := generalPathStoppedShift_prefixAtom X hXcoord hX μ μpath
      ν hν K hK default x hLaw hPathLaw T hT A hA n b
    rw [hSourcePrefix]
    simpa [H, shifted, source, Measure.smul_apply] using hImage
  have hFinite := map_finiteCoordinates_eq_of_prefixAtom_eq
    shifted (μ H • source) s hPrefix
  have hMapSmul (s : Finset ℕ) :
      Measure.map (Finset.restrict s) (μ H • source) =
        μ H • Measure.map (Finset.restrict s) source := by
    have hRestrict : Measurable (Finset.restrict s :
        (ℕ → E) → ∀ i : s, E) :=
      measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
    ext B hB
    rw [Measure.map_apply hRestrict hB]
    change μ H * source (Finset.restrict s ⁻¹' B) =
      μ H * (Measure.map (Finset.restrict s) source) B
    rw [Measure.map_apply hRestrict hB]
  rw [hMapSmul] at hFinite
  simpa [shifted, source, H] using hFinite

/-- Equality of the complete shifted path measure with the scaled canonical
path law. This follows from the finite-coordinate theorem and uniqueness on
the product sigma-algebra; it does not assert a Markov property for the
original process. -/
theorem generalPathStoppedShift_measure_eq
    (X : Ω → ℕ → E) (hXcoord : ∀ i, Measurable (fun ω => X ω i))
    (hX : Measurable X) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (μpath : Measure (ℕ → E)) (ν : E → ℝ≥0∞) (hν : ∑' y, ν y = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ y, ∑' z, K y z = 1)
    (default x : E) (hLaw : Measure.map X μ = μpath)
    (hPathLaw : μpath =
      ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
    (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (generalPathNaturalFiltration X hXcoord) T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A) :
    Measure.map (generalPathRandomTimeShift X T default)
      (μ.restrict (generalPathStoppedAtEndpoint X T A x)) =
      μ (generalPathStoppedAtEndpoint X T A x) •
        ProSto.Poisson.nonExplosionConstructCmPathLaw
          (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
          K hK default := by
  classical
  let H := generalPathStoppedAtEndpoint X T A x
  let shift := generalPathRandomTimeShift X T default
  let source := ProSto.Poisson.nonExplosionConstructCmPathLaw
    (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
    K hK default
  have hMarginal : ∀ s : Finset ℕ,
      ((Measure.map shift (μ.restrict H)).map (Finset.restrict s)) =
        ((μ H • source).map (Finset.restrict s)) := by
    intro s
    have hRestrict : Measurable (Finset.restrict s :
        (ℕ → E) → ∀ i : s, E) :=
      measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
    have hMapSmul :
        Measure.map (Finset.restrict s) (μ H • source) =
          μ H • Measure.map (Finset.restrict s) source := by
      ext B hB
      rw [Measure.map_apply hRestrict hB]
      change μ H * source (Finset.restrict s ⁻¹' B) =
        μ H * (Measure.map (Finset.restrict s) source) B
      rw [Measure.map_apply hRestrict hB]
    have h := generalPathStoppedShift_map_finiteCoordinates X hXcoord hX μ μpath ν hν
      K hK default x hLaw hPathLaw T hT A hA s
    rw [← hMapSmul] at h
    simpa [H, shift, source] using h
  have hFinite : (Measure.map shift (μ.restrict H)) Set.univ ≠ ⊤ := by
    have hShift := measurable_generalPathRandomTimeShift X hXcoord T hT default
    rw [Measure.map_apply hShift MeasurableSet.univ]
    rw [Set.preimage_univ]
    have hRestrict : (μ.restrict H) Set.univ = μ H := by
      simp [Measure.restrict_apply, MeasurableSet.univ, H]
    rw [hRestrict]
    exact ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ H))
      (by simp : μ Set.univ < (⊤ : ℝ≥0∞)))
  have hEq := pathMeasure_eq_of_all_finiteCoordinate_marginals
    (Measure.map shift (μ.restrict H)) (μ H • source) hFinite hMarginal
  simpa [H, shift, source] using hEq

end ProSto.Markov
