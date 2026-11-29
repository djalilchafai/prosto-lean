import ProSto.Conditioning.ConditionalKernelRadonNikodym

/-!
# Countable simultaneous exceptional sets for rational conditional densities

Source: `ch-conditionnement.tex`, proof of `loicond`, lines 1040–1057.

This is deliberately only the countable-intersection substep.  The analytic
facts that the rational densities are ordered and have the stated limits and
right continuity must be established separately; they are not assumptions
hidden in a theorem named `loicond` here.  Once those facts are available as
almost-everywhere statements indexed by the rationals, countability of `ℚ`
puts them on one common almost-everywhere set.
-/

open MeasureTheory

namespace ProSto.Conditioning

variable {F : Type*} [MeasurableSpace F] {ν : Measure F}

/-- Countably many almost-everywhere statements, one for each rational
threshold, hold simultaneously almost everywhere.  This is the set-theoretic
step used when selecting versions of the densities `f_r` in `loicond`.

The proposition `P r y` may bundle any finite collection of requirements at
threshold `r`; pairwise monotonicity can be indexed by a rational threshold
after currying the second index, and then intersected once more by the same
lemma. -/
theorem rational_properties_simultaneously
    (P : ℚ → F → Prop) (hP : ∀ r : ℚ, ∀ᵐ y ∂ν, P r y) :
    ∀ᵐ y ∂ν, ∀ r : ℚ, P r y := by
  exact ae_all_iff.mpr hP

/-- The two-parameter form, used for properties such as `f_r ≤ f_s`.
Countability of the pair of rational indices allows one common exceptional
set for all ordered pairs. -/
theorem rational_pair_properties_simultaneously
    (P : ℚ → ℚ → F → Prop)
    (hP : ∀ r s : ℚ, ∀ᵐ y ∂ν, P r s y) :
    ∀ᵐ y ∂ν, ∀ r s : ℚ, P r s y := by
  rw [ae_all_iff]
  intro r
  exact ae_all_iff.mpr (hP r)

end ProSto.Conditioning
