import ProSto.Markov.ConstructCmNaturalPathFiltration
import ProSto.Markov.ConstructCmFirstReturnSelectedSuffixCylinder

/-!
# Summing the first-return suffix formula over all finite times

Source: `ch-markov.tex:634–649`. For an event `A` in the stopped sigma
algebra, the natural-filtration section theorem derives a measurable prefix
set `C_t` for each slice `A∩{T=t}`. The selected-history cylinder identity is
then applied at each fixed `t`, and the disjoint time fibers are summed.

The theorem is stated for a supplied first-return contract and stopping time
on the canonical path filtration. It concerns only a finite suffix cylinder;
the extension to arbitrary Borel suffix events is a later monotone-class
step.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- Convert the `WithTop` convention for stopping times to the option
convention used by the first-return history specification. -/
def optionNatOfWithTop : WithTop ℕ → Option ℕ
  | ⊤ => none
  | (n : ℕ) => some n

/-- The event `A∩{T=t}` together with a fixed finite cylinder of the suffix
starting at the return time. -/
def constructCmStoppedSuffixFiber
    (x : E) (T : (ℕ → E) → WithTop ℕ) (A : Set (ℕ → E))
    (t m : ℕ) (b : Fin (m + 1) → E) : Set (ℕ → E) :=
  {ω | T ω = (t : WithTop ℕ) ∧ ω ∈ A ∧
    constructCmPathSuffixSegment t m ω = b}

/-- Union over all finite return times of the selected suffix-cylinder event.
The complement `{T=∞}` is excluded by construction. -/
def constructCmStoppedFiniteSuffixEvent
    (x : E) (T : (ℕ → E) → WithTop ℕ) (A : Set (ℕ → E))
    (m : ℕ) (b : Fin (m + 1) → E) : Set (ℕ → E) :=
  ⋃ t : ℕ, constructCmStoppedSuffixFiber x T A t m b

/-- The source's sum over finite stopping times, for the canonical
`construct-cm` path law and finite-prefix past sections. The sets `C_t` are
derived from `A∈F_T` using `constructCmStoppedEvent_section`; they are not
postulated. -/
theorem constructCmPathLaw_firstReturnSuffix_cylinder_stoppedEvent
    (ν : E → ℝ≥0∞) (hν : ∑' x, ν x = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ x, ∑' y, K x y = 1)
    (default x : E) (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (A : Set (ℕ → E)) (hA : MeasurableSet[hT.measurableSpace] A)
    (hFirst : ∀ᵐ ω ∂(ProSto.Poisson.nonExplosionConstructCmPathLaw
      ν hν K hK default),
      FirstReturnTimeAt (fun n ω => ω n) x
        (fun ω => optionNatOfWithTop (T ω)) ω)
    (m : ℕ) (b : Fin (m + 1) → E) (hb : b 0 = x) :
    (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
      (constructCmStoppedFiniteSuffixEvent x T A m b) =
      (∑' t : ℕ,
        ∑' a : {a : FirstReturnPrefixSlice x t // a.val ∈
            Classical.choose (constructCmStoppedEvent_section
              (E := E) T hT A hA t)},
          constructCmEFinitePathWeight ν K t a.val.val) *
        (∏ j : Fin m, K (b ⟨j.val, by omega⟩)
          (b ⟨j.val + 1, by omega⟩)) := by
  classical
  let μ := ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
  let C : ∀ t, Set (Fin (t + 1) → E) := fun t =>
    Classical.choose (constructCmStoppedEvent_section
      (E := E) T hT A hA t)
  let Topt : (ℕ → E) → Option ℕ := fun ω => optionNatOfWithTop (T ω)
  let fiber : ℕ → Set (ℕ → E) := fun t =>
    constructCmStoppedSuffixFiber x T A t m b
  let tailWeight := ∏ j : Fin m,
    K (b ⟨j.val, by omega⟩) (b ⟨j.val + 1, by omega⟩)
  have hSections (t : ℕ) : MeasurableSet (C t) ∧
      (ProSto.Poisson.nonExplosionPathPrefixE (E := E) t) ⁻¹' C t =
        A ∩ {ω | T ω = (t : WithTop ℕ)} :=
    Classical.choose_spec (constructCmStoppedEvent_section
      (E := E) T hT A hA t)
  have hSectionEq (t : ℕ) :
      (ProSto.Poisson.nonExplosionPathPrefixE (E := E) t) ⁻¹' C t =
        A ∩ {ω | T ω = (t : WithTop ℕ)} := (hSections t).2
  have hTopt (t : ℕ) (ω : ℕ → E) :
      T ω = (t : WithTop ℕ) ↔ Topt ω = some t := by
    constructor
    · intro h
      simp [Topt, optionNatOfWithTop, h]
    · intro h
      cases hTval : T ω with
      | top => simp [Topt, optionNatOfWithTop, hTval] at h
      | coe n =>
        simp [Topt, optionNatOfWithTop, hTval] at h
        simpa [h]
  have hSelectedFiber (t : ℕ) : fiber t =
      {ω | Topt ω = some t ∧
        ProSto.Poisson.nonExplosionPathPrefixE t ω ∈ C t ∧
        constructCmPathSuffixSegment t m ω = b} := by
    ext ω
    constructor
    · rintro ⟨hTime, hAω, hSuffix⟩
      refine ⟨(hTopt t ω).mp hTime, ?_, hSuffix⟩
      change ProSto.Poisson.nonExplosionPathPrefixE t ω ∈ C t
      have hPreimage : ω ∈
          (ProSto.Poisson.nonExplosionPathPrefixE (E := E) t) ⁻¹' C t :=
        (hSectionEq t).symm ▸ (show ω ∈ A ∩ {ω | T ω = (t : WithTop ℕ)}
          from ⟨hAω, hTime⟩)
      exact Set.mem_preimage.mp hPreimage
    · rintro ⟨hTime, hPrefix, hSuffix⟩
      have hAω : ω ∈ A ∧ T ω = (t : WithTop ℕ) := by
        have hPreimage : ω ∈
            (ProSto.Poisson.nonExplosionPathPrefixE (E := E) t) ⁻¹' C t :=
          Set.mem_preimage.mpr hPrefix
        rw [hSectionEq t] at hPreimage
        exact ⟨hPreimage.1, hPreimage.2⟩
      exact ⟨hAω.2, hAω.1, hSuffix⟩
  have hDisj : Pairwise (Function.onFun Disjoint fiber) := by
    intro t₁ t₂ hne
    change Disjoint (fiber t₁) (fiber t₂)
    rw [Set.disjoint_left]
    intro ω hω₁ hω₂
    apply hne
    exact WithTop.coe_injective (hω₁.1.symm.trans hω₂.1)
  have hAambient : MeasurableSet A := hT.measurableSpace_le _ hA
  have hMeas (t : ℕ) : MeasurableSet (fiber t) := by
    change MeasurableSet ({ω | T ω = (t : WithTop ℕ)} ∩
      {ω | ω ∈ A ∧ constructCmPathSuffixSegment t m ω = b})
    apply MeasurableSet.inter
    · exact (constructCmNaturalPathFiltration (E := E)).le t _
        (hT.measurableSet_eq t)
    · change MeasurableSet (A ∩ {ω | constructCmPathSuffixSegment t m ω = b})
      apply MeasurableSet.inter hAambient
      apply (measurableSet_singleton b).preimage
      apply Measurable.of_eval
      intro j
      exact measurable_pi_apply (t + j.val)
  rw [show constructCmStoppedFiniteSuffixEvent x T A m b =
      ⋃ t : ℕ, fiber t by rfl]
  rw [measure_iUnion hDisj hMeas]
  calc
    (∑' t : ℕ, μ (fiber t)) =
        ∑' t : ℕ,
          (∑' a : {a : FirstReturnPrefixSlice x t // a.val ∈ C t},
            constructCmEFinitePathWeight ν K t a.val.val) * tailWeight := by
      apply tsum_congr
      intro t
      rw [hSelectedFiber t]
      exact constructCmPathLaw_selectedFirstReturnSuffix_cylinder_mass
        ν hν K hK default x Topt hFirst t m (C t) b hb
    _ = (∑' t : ℕ,
        ∑' a : {a : FirstReturnPrefixSlice x t // a.val ∈ C t},
          constructCmEFinitePathWeight ν K t a.val.val) * tailWeight :=
      ENNReal.tsum_mul_right

end ProSto.Markov
