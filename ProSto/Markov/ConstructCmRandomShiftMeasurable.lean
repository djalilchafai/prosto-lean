import ProSto.Markov.ConstructCmNaturalPathFiltration

/-!
# Measurability of the path shifted at a stopping time

Source: the shifted path `θ_T(X)` in `ch-markov.tex:634–649`. This module
constructs the random shift on the canonical path space and proves its
measurability from the stopping-time fibers. It does not assume that the shift
is measurable, nor does it identify its law.
-/

open MeasureTheory

namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- The complete embedded path viewed from the stopping time; at `T=∞` it is
assigned the fixed path constantly equal to `default`. -/
def constructCmRandomTimeShift (T : (ℕ → E) → WithTop ℕ) (default : E)
    (ω : ℕ → E) : ℕ → E := fun k =>
  match T ω with
  | ⊤ => default
  | (t : ℕ) => ω (t + k)

/-- A stopping time for the canonical prefix filtration has measurable finite
fibers in the ambient path σ-algebra. -/
theorem measurableSet_constructCmStoppingFiber
    (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (t : ℕ) : MeasurableSet {ω | T ω = (t : WithTop ℕ)} := by
  exact (constructCmNaturalPathFiltration (E := E)).le t _ (hT.measurableSet_eq t)

/-- The infinite-time fiber is the complement of the countable union of finite
fibers, so it is measurable in the ambient path σ-algebra. -/
theorem measurableSet_constructCmStoppingTopFiber
    (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T) :
    MeasurableSet {ω | T ω = ⊤} := by
  have hUnion : (⋃ t : ℕ, {ω | T ω = (t : WithTop ℕ)})ᶜ =
      {ω | T ω = ⊤} := by
    ext ω
    cases hval : T ω with
    | top => simp [hval]
    | coe t => simp [hval]
  rw [← hUnion]
  exact (MeasurableSet.iUnion fun t =>
    measurableSet_constructCmStoppingFiber T hT t).compl

/-- Each coordinate of the random-time shift is measurable: its singleton
fiber is the countable union of the finite stopping fibers intersected with
the corresponding coordinate fiber, together with the `T=∞` case. -/
theorem measurable_constructCmRandomTimeShift
    (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (default : E) : Measurable (constructCmRandomTimeShift T default) := by
  classical
  apply measurable_pi_iff.mpr
  intro k
  apply measurable_to_countable'
  intro e
  let finiteFibers := fun t : ℕ =>
    {ω : ℕ → E | T ω = (t : WithTop ℕ)} ∩ {ω | ω (t + k) = e}
  let topFiber := {ω : ℕ → E | T ω = ⊤}
  have hFinite (t : ℕ) : MeasurableSet (finiteFibers t) := by
    have hEval : MeasurableSet {ω : ℕ → E | ω (t + k) = e} := by
      have hEval' : MeasurableSet
          ((fun ω : ℕ → E => ω (t + k)) ⁻¹' ({e} : Set E)) :=
        (measurable_pi_apply (t + k)) (measurableSet_singleton e)
      have hSet : {ω : ℕ → E | ω (t + k) = e} =
          (fun ω : ℕ → E => ω (t + k)) ⁻¹' ({e} : Set E) := by
        ext ω
        simp
      rw [hSet]
      exact hEval'
    exact (measurableSet_constructCmStoppingFiber T hT t).inter
      hEval
  have hTop : MeasurableSet topFiber :=
    measurableSet_constructCmStoppingTopFiber T hT
  have hPreimage :
      (fun ω => constructCmRandomTimeShift T default ω k) ⁻¹' {e} =
        (if default = e then topFiber else ∅) ∪ ⋃ t : ℕ, finiteFibers t := by
    ext ω
    by_cases htop : T ω = ⊤
    · simp [constructCmRandomTimeShift, htop, topFiber, finiteFibers]
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htop
      have hTval : T ω = (t : WithTop ℕ) := ht.symm
      simp [constructCmRandomTimeShift, hTval, finiteFibers, topFiber]
  rw [hPreimage]
  by_cases he : default = e
  · simpa [he] using hTop.union (MeasurableSet.iUnion hFinite)
  · simpa [he] using MeasurableSet.iUnion hFinite

end ProSto.Markov
