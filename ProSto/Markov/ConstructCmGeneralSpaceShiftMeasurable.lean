import ProSto.Markov.ConstructCmGeneralSpaceStoppedSection

/-!
# Measurability of the random shift on a general process space

Source: the path `(X_{T+n})_{n≥0}` in `ch-markov.tex:634–649`. Each shifted
coordinate is decomposed over the countable fibers `{T=t}`, together with the
separate `{T=∞}` fiber. Thus the random shift is proved measurable from the
stopping-time and coordinate measurability assumptions; it is not postulated.
-/

open MeasureTheory

noncomputable section

namespace ProSto.Markov

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- Shift a random trajectory by its stopping time; assign `default` at an
infinite stopping time. The value on `{T=∞}` is immaterial for the stopped
finite-time identities, but makes this a total map. -/
def generalPathRandomTimeShift (X : Ω → ℕ → E) (T : Ω → WithTop ℕ)
    (default : E) (ω : Ω) : ℕ → E := fun k =>
  match T ω with
  | ⊤ => default
  | (t : ℕ) => X ω (t + k)

/-- Finite stopping-time fibers are measurable in the ambient space. -/
theorem measurableSet_generalPathStoppingFiber
    (X : Ω → ℕ → E) (hX : ∀ i, Measurable (fun ω => X ω i))
    (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (generalPathNaturalFiltration X hX) T) (t : ℕ) :
    MeasurableSet {ω | T ω = (t : WithTop ℕ)} :=
  (generalPathNaturalFiltration X hX).le t _ (hT.measurableSet_eq t)

/-- The `{T=∞}` fiber is the complement of the countable union of its finite
fibers and hence is measurable. -/
theorem measurableSet_generalPathStoppingTopFiber
    (X : Ω → ℕ → E) (hX : ∀ i, Measurable (fun ω => X ω i))
    (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (generalPathNaturalFiltration X hX) T) :
    MeasurableSet {ω | T ω = ⊤} := by
  have hUnion : (⋃ t : ℕ, {ω | T ω = (t : WithTop ℕ)})ᶜ =
      {ω | T ω = ⊤} := by
    ext ω
    cases hval : T ω with
    | top => simp [hval]
    | coe t => simp [hval]
  rw [← hUnion]
  exact (MeasurableSet.iUnion fun t =>
    measurableSet_generalPathStoppingFiber X hX T hT t).compl

/-- Each coordinate of the shifted trajectory is measurable, by a countable
union of finite stopping fibers and the `{T=∞}` case. -/
theorem measurable_generalPathRandomTimeShift
    (X : Ω → ℕ → E) (hX : ∀ i, Measurable (fun ω => X ω i))
    (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (generalPathNaturalFiltration X hX) T)
    (default : E) : Measurable (generalPathRandomTimeShift X T default) := by
  classical
  apply measurable_pi_iff.mpr
  intro k
  apply measurable_to_countable'
  intro e
  let finiteFiber (t : ℕ) :=
    {ω : Ω | T ω = (t : WithTop ℕ)} ∩ {ω | X ω (t + k) = e}
  let topFiber := {ω : Ω | T ω = ⊤}
  have hFinite (t : ℕ) : MeasurableSet (finiteFiber t) := by
    have hEval : MeasurableSet {ω : Ω | X ω (t + k) = e} :=
      (hX (t + k)) (measurableSet_singleton e)
    exact (measurableSet_generalPathStoppingFiber X hX T hT t).inter hEval
  have hTop : MeasurableSet topFiber :=
    measurableSet_generalPathStoppingTopFiber X hX T hT
  have hPreimage :
      (fun ω => generalPathRandomTimeShift X T default ω k) ⁻¹' {e} =
        (if default = e then topFiber else ∅) ∪ ⋃ t : ℕ, finiteFiber t := by
    ext ω
    by_cases htop : T ω = ⊤
    · simp [generalPathRandomTimeShift, htop, topFiber, finiteFiber]
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htop
      have hTval : T ω = (t : WithTop ℕ) := ht.symm
      simp [generalPathRandomTimeShift, hTval, finiteFiber, topFiber]
  rw [hPreimage]
  by_cases he : default = e
  · simpa [he] using hTop.union (MeasurableSet.iUnion hFinite)
  · simpa [he] using MeasurableSet.iUnion hFinite

end ProSto.Markov
