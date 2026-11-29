import Mathlib

/-!
# Countable assembly in the discrete conditional-expectation construction

Source: `ch-conditionnement.tex`, construction of conditional expectation for
a discrete sub-σ-algebra, lines 261--279. After checking the identity on each
atom, the course passes to an arbitrary event in the sub-σ-algebra by
countable additivity / linearity. This module formalizes that assembly step:
if two integrable functions have equal integrals on every selected atom of a
countable measurable disjoint family, then their integrals agree on the union
of those atoms.

The separate atomwise calculation is in `DiscreteConditionalAverage.lean`.
This lemma does not construct the countable sum defining the conditional
expectation, nor derive integrability of that sum.
-/

namespace ProSto.Conditioning

open MeasureTheory

/-- Assemble the atomwise approximation identities over an arbitrary
countable subunion of a measurable disjoint partition. This is the passage
from tests by single-atom indicators to tests by indicators of events in the
discrete σ-algebra. -/
theorem discrete_conditional_integral_on_union
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℕ → Set Ω) (X Y : Ω → ℝ) (S : Set ℕ)
    (hB : ∀ n, MeasurableSet (B n))
    (hDisjoint : Pairwise fun i j => Disjoint (B i) (B j))
    (hX : IntegrableOn X (⋃ n ∈ S, B n) μ)
    (hY : IntegrableOn Y (⋃ n ∈ S, B n) μ)
    (hAtom : ∀ n ∈ S, ∫ x in B n, Y x ∂μ = ∫ x in B n, X x ∂μ) :
    ∫ x in ⋃ n ∈ S, B n, Y x ∂μ = ∫ x in ⋃ n ∈ S, B n, X x ∂μ := by
  let selected : Set ℕ := {n | n ∈ S}
  have hUnion : (⋃ n : selected, B n.1) = ⋃ n ∈ S, B n := by
    ext x
    simp [selected]
  have hDisjointSelected : Pairwise fun i j : selected =>
      Disjoint (B i.1) (B j.1) := by
    intro i j hij
    apply hDisjoint
    intro heq
    apply hij
    exact Subtype.ext heq
  have hXSelected : IntegrableOn X (⋃ n : selected, B n.1) μ := by
    rw [hUnion]
    exact hX
  have hYSelected : IntegrableOn Y (⋃ n : selected, B n.1) μ := by
    rw [hUnion]
    exact hY
  rw [← hUnion]
  calc
    ∫ x in ⋃ n : selected, B n.1, Y x ∂μ =
        ∑' n : selected, ∫ x in B n.1, Y x ∂μ :=
      integral_iUnion (fun n : selected => hB n.1) hDisjointSelected hYSelected
    _ = ∑' n : selected, ∫ x in B n.1, X x ∂μ := by
      apply tsum_congr
      intro n
      exact hAtom n.1 n.property
    _ = ∫ x in ⋃ n : selected, B n.1, X x ∂μ := by
      symm
      exact integral_iUnion (fun n : selected => hB n.1)
        hDisjointSelected hXSelected

end ProSto.Conditioning
