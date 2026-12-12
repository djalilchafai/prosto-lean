import ProSto.Markov.ConstructCmFiniteSuffixCylinder
import ProSto.Markov.ConstructCmNaturalPathFiltration

/-!
# A selected prefix followed by a finite suffix cylinder

Source: `ch-markov.tex:634–649`, where each fixed-time stopped-event slice is
reduced to finite histories and the suffix transition weight is factored out.
This helper removes the first-return restriction from the deterministic-time
cylinder calculation: the selected prefixes are arbitrary, subject only to
their endpoint matching the first suffix state.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
  [Countable E]

/-- The event specifying that the path prefix through `t` lies in `C` and
that the next `m+1` coordinates form the prescribed suffix `b`. -/
def constructCmSelectedPrefixSuffixEvent (t m : ℕ)
    (C : Set (Fin (t + 1) → E)) (b : Fin (m + 1) → E) : Set (ℕ → E) :=
  {ω | ProSto.Poisson.nonExplosionPathPrefixE t ω ∈ C ∧
    constructCmPathSuffixSegment t m ω = b}

/-- The selected-prefix/suffix event is the disjoint union of its complete
prefix-history cylinders, restricted to histories whose endpoint matches
the first suffix state. -/
theorem constructCmSelectedPrefixSuffixEvent_eq_iUnion
    (t m : ℕ) (C : Set (Fin (t + 1) → E)) (b : Fin (m + 1) → E) :
    constructCmSelectedPrefixSuffixEvent t m C b =
      ⋃ a : {a : Fin (t + 1) → E // a ∈ C ∧ a (Fin.last t) = b 0},
        {ω | ProSto.Poisson.nonExplosionPathPrefixE t ω = a.val ∧
          constructCmPathSuffixSegment t m ω = b} := by
  classical
  ext ω
  constructor
  · rintro ⟨hC, hSuffix⟩
    let a : Fin (t + 1) → E := ProSto.Poisson.nonExplosionPathPrefixE t ω
    have hEnd : a (Fin.last t) = b 0 := by
      have h := congrFun hSuffix (⟨0, by omega⟩ : Fin (m + 1))
      change ω t = b 0 at h
      simpa [a, ProSto.Poisson.nonExplosionPathPrefixE] using h
    refine Set.mem_iUnion.mpr ⟨⟨a, hC, hEnd⟩, ?_⟩
    exact ⟨rfl, hSuffix⟩
  · intro h
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp h
    exact ⟨ha.1 ▸ a.property.1, ha.2⟩

/-- Canonical path-law probability of a selected prefix followed by a finite
suffix cylinder. The sum ranges over all selected prefix histories ending in
the first suffix state; the suffix transition weight is common to every
history and is factored out. -/
theorem constructCmPathLaw_selectedPrefix_suffix_cylinder
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (default : E) (t m : ℕ)
    (C : Set (Fin (t + 1) → E)) (hC : MeasurableSet C)
    (b : Fin (m + 1) → E) :
    (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
      (constructCmSelectedPrefixSuffixEvent t m C b) =
      (∑' a : {a : Fin (t + 1) → E // a ∈ C ∧ a (Fin.last t) = b 0},
        constructCmEFinitePathWeight ν K t a.val) *
        (∏ j : Fin m, K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)) := by
  classical
  let μ := ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
  let I := {a : Fin (t + 1) → E // a ∈ C ∧ a (Fin.last t) = b 0}
  let event (a : I) := {ω | ProSto.Poisson.nonExplosionPathPrefixE t ω = a.val ∧
    constructCmPathSuffixSegment t m ω = b}
  let : Countable I := Subtype.val_injective.countable
  have hDisj : Pairwise (Function.onFun Disjoint event) := by
    intro a₁ a₂ hne
    change Disjoint (event a₁) (event a₂)
    rw [Set.disjoint_left]
    intro ω hω₁ hω₂
    apply hne
    apply Subtype.ext
    exact hω₁.1.symm.trans hω₂.1
  have hMeas (a : I) : MeasurableSet (event a) := by
    simp only [event, Set.ofPred_and]
    apply MeasurableSet.inter
    · exact (measurableSet_singleton a.val).preimage
        (ProSto.Poisson.measurable_nonExplosionPathPrefixE (E := E) t)
    · have hSuffixMeas : Measurable (constructCmPathSuffixSegment t m :
          (ℕ → E) → Fin (m + 1) → E) :=
        measurable_pi_iff.mpr (fun j => measurable_pi_apply (t + j.val))
      exact (measurableSet_singleton b).preimage hSuffixMeas
  rw [constructCmSelectedPrefixSuffixEvent_eq_iUnion]
  rw [measure_iUnion hDisj hMeas]
  simp only [μ, event]
  rw [show (∑' a : I,
      μ {ω | ProSto.Poisson.nonExplosionPathPrefixE t ω = a.val ∧
        constructCmPathSuffixSegment t m ω = b}) =
      ∑' a : I, constructCmEFinitePathWeight ν K t a.val *
        (∏ j : Fin m, K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)) by
    apply tsum_congr
    intro a
    have hEvent : {ω : ℕ → E |
        ProSto.Poisson.nonExplosionPathPrefixE t ω = a.val ∧
          constructCmPathSuffixSegment t m ω = b} =
        {ω | ProSto.Poisson.nonExplosionPathPrefixE t ω = a.val ∧
          constructCmPathSuffixSegment t m ω = b} := rfl
    rw [hEvent]
    exact constructCmPathLaw_prefix_suffix_cylinder ν hν K hK default t m
      a.val b a.property.2]
  rw [← ENNReal.tsum_mul_right]

end ProSto.Markov
