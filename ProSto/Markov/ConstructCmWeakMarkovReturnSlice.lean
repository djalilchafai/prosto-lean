import ProSto.Poisson.NonExplosionMarkovPathLaw
import ProSto.Markov.WeakMarkovMeasureCylinderSlice

/-!
# Weak Markov return slice for the canonical `construct-cm` path law

Sources: `ch-markov.tex:1075–1097` (canonical finite path cylinders) and the
one-step survival-slice calculation in `MeanVisitsCylinderAssembly`. This
module instantiates the existing cylinder-representation theorem on the
actual path law produced by `construct-cm`: it does not assume a separate
Markov path measure or its cylinder representation.

The result is only the one-step weak-Markov identity on a finite
pre-return slice. Extending it to the full shifted-path functional required
by `StrongMarkovAtFirstHit` remains open; that is the key remaining input to
the successive-return contract.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
  [Countable E]

/-- The canonical `construct-cm` path law satisfies the source's
measure-level one-step weak-Markov identity on every finite survival slice.
The first-return property is needed only almost surely, as in the existing
cylinder decomposition. -/
theorem constructCm_weakMarkov_beforeReturnStep
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (default : E) (x : E) (T : (ℕ → E) → Option ℕ)
    (hFirst : ∀ᵐ ω ∂(ProSto.Poisson.nonExplosionConstructCmPathLaw
      ν hν K hK default),
      FirstReturnTimeAt (fun n ω => ω n) x T ω) :
    WeakMarkovBeforeReturnStep
      (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
      (fun n ω => ω n) T K := by
  classical
  let pathLaw := ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
  let cyl : FiniteCylinderMarkovLaw E := {
    cylinderMass := constructCmEFinitePathWeight ν K
    kernel := K
    chainRule := by
      intro n a y
      rw [← constructCmEHistory_singleton_probability ν hν K hK default
        (n + 1) (Fin.snoc a y)]
      have hEvent :
          {ω : Markov.UniformSequence |
            constructCmEHistory ν hν K hK default (n + 1) ω = Fin.snoc a y} =
          {ω | constructCmEHistory ν hν K hK default n ω = a ∧
            constructCmEState ν hν K hK default ω (n + 1) = y} := by
        ext ω
        change (fun i : Fin (n + 2) =>
          constructCmEState ν hν K hK default ω i.val) = Fin.snoc a y ↔ _
        rw [funext_iff]
        constructor
        · intro hi
          constructor
          · funext i
            simpa [constructCmEHistory, Fin.snoc_castSucc] using hi i.castSucc
          · simpa [constructCmEHistory, Fin.snoc_last] using
              hi (Fin.last (n + 1))
        · rintro ⟨hi, hy⟩ i
          refine Fin.lastCases ?_ ?_ i
          · simpa [constructCmEHistory, Fin.snoc_last] using hy
          · intro j
            simpa [constructCmEHistory, Fin.snoc_castSucc] using congrFun hi j
      rw [hEvent,
        constructCmEHistory_joint_transition_atom ν hν K hK default n a y]
      have hMapMass :
          (Measure.map (fun ω => constructCmEHistory ν hν K hK default n ω)
            uniformSequenceMeasure) {a} = constructCmEFinitePathWeight ν K n a := by
        rw [Measure.map_apply
          (measurable_constructCmEHistory ν hν K hK default n)
          (measurableSet_singleton a)]
        exact constructCmEHistory_singleton_probability ν hν K hK default n a
      rw [hMapMass]
      calc
        constructCmEFinitePathWeight ν K n a * K (a ⟨n, by omega⟩) y =
            K (a ⟨n, by omega⟩) y *
              constructCmEFinitePathWeight ν K n a := mul_comm _ _
        _ = K (a (Fin.last n)) y *
              constructCmEFinitePathWeight ν K n a := by
                congr 1
  }
  let rep : MarkovPathMeasureRepresentation E := {
    pathMeasure := pathLaw
    finiteCylinderLaw := cyl
    cylinderMeasure_eq_mass := by
      intro n a
      have hEvent : pathHistoryCylinder n a =
        (ProSto.Poisson.nonExplosionPathPrefixE n) ⁻¹' {a} := by
        ext ω
        change (∀ i : Fin (n + 1), ω i.val = a i) ↔
          (fun i : Fin (n + 1) => ω i.val) = a
        rw [funext_iff]
      rw [hEvent, ← Measure.map_apply
        (ProSto.Poisson.measurable_nonExplosionPathPrefixE (E := E) n)
        (measurableSet_singleton a)]
      exact ProSto.Poisson.nonExplosionConstructCmPathLaw_prefix_cylinder
        ν hν K hK default n a
  }
  have hFirstRep : ∀ᵐ ω ∂rep.pathMeasure,
      FirstReturnTimeAt (fun n ω => ω n) x T ω := by
    change ∀ᵐ ω ∂pathLaw, _
    exact hFirst
  exact weakMarkovBeforeReturnStep_of_pathMeasureRepresentation rep x T hFirstRep

end ProSto.Markov
