import Mathlib.Analysis.Real.Cardinality

/-! Source occurrence `ch-conditionnement.tex:claim-669-130`, lines 669–712.

This module proves the cardinal identities and the usual equivalent
characterization of the continuum hypothesis stated in the commented note.
Gödel–Cohen independence from ZFC is a separate remaining obligation. -/

namespace ProSto.Conditioning
open Cardinal

/-- The continuum is the cardinality of the real line. -/
theorem source_continuum_eq_real_cardinality : #ℝ = Cardinal.continuum.{0} :=
  Cardinal.mk_real

/-- The powerset of the natural numbers has cardinality continuum. -/
theorem source_powerset_nat_cardinality_eq_continuum :
    #(Set ℕ) = Cardinal.continuum.{0} := by
  rw [Cardinal.mk_set, Cardinal.mk_nat]
  rfl

/-- The commented source's formulation of the continuum hypothesis. -/
def sourceContinuumHypothesis : Prop :=
  Cardinal.continuum.{0} = Cardinal.aleph.{0} 1

/-- The continuum hypothesis says that continuum is the first uncountable
cardinal. -/
theorem source_continuumHypothesis_iff_no_intermediate_cardinal :
    sourceContinuumHypothesis ↔
      ∀ κ : Cardinal.{0}, Cardinal.aleph0 ≤ κ →
        κ ≤ Cardinal.continuum.{0} →
        κ = Cardinal.aleph0 ∨ κ = Cardinal.continuum.{0} := by
  constructor
  · intro hCH κ h0 htop
    by_cases hEq : κ = Cardinal.aleph0
    · exact Or.inl hEq
    · have hlt : Cardinal.aleph0 < κ := lt_of_le_of_ne h0 (Ne.symm hEq)
      have h1le : Cardinal.aleph.{0} 1 ≤ κ :=
        (Cardinal.aleph_one_le_iff).2 hlt
      rw [hCH] at htop
      have hEq1 : κ = Cardinal.aleph.{0} 1 := le_antisymm htop h1le
      exact Or.inr (hEq1.trans hCH.symm)
  · intro hNo
    have h1leC : Cardinal.aleph.{0} 1 ≤ Cardinal.continuum.{0} :=
      (Cardinal.aleph_one_le_iff).2 Cardinal.aleph0_lt_continuum
    rcases hNo (Cardinal.aleph.{0} 1)
        (le_of_lt Cardinal.aleph0_lt_aleph_one) h1leC with h0 | hC
    · have hne : Cardinal.aleph.{0} 1 ≠ Cardinal.aleph0 :=
        ne_of_gt Cardinal.aleph0_lt_aleph_one
      exact False.elim (hne h0)
    · exact hC.symm

end ProSto.Conditioning
