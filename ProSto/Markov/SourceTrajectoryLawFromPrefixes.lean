import ProSto.Markov.ConstructCmFiniteDimensionalLawExt
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! Equality in law of trajectories is equivalent to equality in law of
all consecutive initial observation vectors (`ch-markov.tex`, lines 83–86). -/

open MeasureTheory

namespace ProSto.Markov

variable {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]

/-- If a finite coordinate set is contained in a prefix, its law is the
coordinate projection of the law of that prefix. -/
private theorem trajectoryLaw_restrict_via_prefix (P : Measure Ω) (X : ℕ → Ω → E)
    (hX : ∀ n, Measurable (X n)) (s : Finset ℕ) (m : ℕ) (bound : ∀ i : s, i.val ≤ m) :
    (P.map (fun ω n => X n ω)).map (Finset.restrict s) =
      (P.map (fun ω (i : Fin (m + 1)) => X i ω)).map
        (fun p (i : s) => p ⟨i.val, Nat.lt_succ_of_le (bound i)⟩) := by
  have hR : Measurable (Finset.restrict s : (ℕ → E) → s → E) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
  have hF : Measurable (fun (p : Fin (m + 1) → E) (i : s) =>
      p ⟨i.val, Nat.lt_succ_of_le (bound i)⟩) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  rw [Measure.map_map hR (measurable_pi_iff.mpr hX),
    Measure.map_map hF (measurable_pi_iff.mpr fun (i : Fin (m + 1)) => hX i)]
  rfl

/-- The laws of arbitrary processes on the product sigma-algebra agree precisely
when the observation vectors through each finite horizon have the same law. -/
theorem trajectoryLaw_eq_iff_prefix_laws (P : Measure Ω) (Q : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (X : ℕ → Ω → E) (Y : ℕ → Ω' → E)
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n)) :
    P.map (fun ω n => X n ω) = Q.map (fun ω n => Y n ω) ↔
      ∀ m : ℕ, P.map (fun ω (i : Fin (m + 1)) => X i ω) =
        Q.map (fun ω (i : Fin (m + 1)) => Y i ω) := by
  constructor
  · intro h m
    let r : (ℕ → E) → Fin (m + 1) → E := fun p i => p i.val
    have hr : Measurable r := measurable_pi_iff.mpr fun i => measurable_pi_apply i.val
    have heq := congrArg (Measure.map r) h
    rwa [Measure.map_map hr (measurable_pi_iff.mpr hX),
      Measure.map_map hr (measurable_pi_iff.mpr hY)] at heq
  · intro hp
    apply pathMeasure_eq_of_all_finiteCoordinate_marginals
    · rw [Measure.map_apply (measurable_pi_iff.mpr hX) MeasurableSet.univ]
      simp
    · intro s
      let m := s.sup id
      have bound (i : s) : i.val ≤ m := Finset.le_sup (f := id) i.property
      rw [trajectoryLaw_restrict_via_prefix P X hX s m bound,
        trajectoryLaw_restrict_via_prefix Q Y hY s m bound, hp m]

end ProSto.Markov
