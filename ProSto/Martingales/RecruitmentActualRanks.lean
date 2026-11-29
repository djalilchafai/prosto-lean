import Mathlib.Probability.Distributions.Uniform
import ProSto.Martingales.IIDEmpiricalSourceExchangeability
import Mathlib.GroupTheory.Perm.Fin

/-! Actual relative and absolute ranks in the source recruitment model.
Index i represents source candidate i+1; rank zero represents source rank1. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Martingales

def recruitmentRelativeRankZero {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (i : Fin N) (ω : Ω) : ℕ :=
  (Finset.univ.filter (fun j : Fin i.val => Z i ω < Z ⟨j.val, j.isLt.trans i.isLt⟩ ω)).card

def recruitmentRelativeRank {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (i : Fin N) (ω : Ω) : Fin (i.val+1) :=
  ⟨recruitmentRelativeRankZero Z i ω, Nat.lt_succ_iff.mpr (by
    simpa only [recruitmentRelativeRankZero, Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.filter_subset (fun j : Fin i.val => Z i ω < Z ⟨j.val, j.isLt.trans i.isLt⟩ ω) Finset.univ))⟩

def recruitmentAbsoluteRankZero {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (i : Fin N) (ω : Ω) : ℕ :=
  (Finset.univ.filter (fun j : Fin N => Z i ω < Z j ω)).card

theorem recruitmentAbsoluteRankZero_lt {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (i : Fin N) (ω : Ω) : recruitmentAbsoluteRankZero Z i ω < N := by
  classical
  have hs : (Finset.univ.filter (fun j : Fin N => Z i ω < Z j ω)) ⊂ Finset.univ := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro he
    have h : i ∈ Finset.univ.filter (fun j : Fin N => Z i ω < Z j ω) := he.symm ▸ Finset.mem_univ i
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false] using h
  simpa only [recruitmentAbsoluteRankZero, Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hs

def recruitmentAbsoluteRank {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (i : Fin N) (ω : Ω) : Fin N :=
  ⟨recruitmentAbsoluteRankZero Z i ω, recruitmentAbsoluteRankZero_lt Z i ω⟩

theorem recruitment_relative_record_iff {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (i : Fin N) (ω : Ω) :
    recruitmentRelativeRankZero Z i ω=0 ↔
      ∀ j : Fin i.val, Z ⟨j.val, j.isLt.trans i.isLt⟩ ω ≤ Z i ω := by
  classical
  simp [recruitmentRelativeRankZero, Finset.filter_eq_empty_iff]

theorem recruitment_absolute_best_iff {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (i : Fin N) (ω : Ω) :
    recruitmentAbsoluteRankZero Z i ω=0 ↔ ∀ j : Fin N, Z j ω ≤ Z i ω := by
  classical
  simp [recruitmentAbsoluteRankZero, Finset.filter_eq_empty_iff]

end ProSto.Martingales
