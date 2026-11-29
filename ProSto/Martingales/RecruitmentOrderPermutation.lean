import ProSto.Martingales.RecruitmentActualRanks

/-! Strict score comparisons are exactly reversed by the actual absolute
ranks, so tie-free observations determine a genuine permutation. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Martingales

theorem recruitment_absolute_rank_strict_reverse {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (ω : Ω) (i j : Fin N) (hij : Z i ω < Z j ω) :
    recruitmentAbsoluteRankZero Z j ω < recruitmentAbsoluteRankZero Z i ω := by
  classical
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hij.trans hk
  · intro he
    have hj : j ∈ Finset.univ.filter (fun k : Fin N => Z i ω < Z k ω) := by simp [hij]
    rw [← he] at hj
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false] using hj

theorem recruitment_absolute_rank_injective {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (ω : Ω) (hinj : Function.Injective (fun i => Z i ω)) :
    Function.Injective (fun i => recruitmentAbsoluteRank Z i ω) := by
  intro i j he
  have hr : recruitmentAbsoluteRankZero Z i ω=recruitmentAbsoluteRankZero Z j ω := congrArg Fin.val he
  rcases lt_trichotomy (Z i ω) (Z j ω) with hij | hij | hij
  · exact False.elim ((ne_of_lt (recruitment_absolute_rank_strict_reverse Z ω i j hij)) hr.symm)
  · exact hinj hij
  · exact False.elim ((ne_of_lt (recruitment_absolute_rank_strict_reverse Z ω j i hij)) hr)

def recruitmentOrderPermutation {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (ω : Ω) (hinj : Function.Injective (fun i => Z i ω)) : Equiv.Perm (Fin N) :=
  Equiv.ofBijective (fun i => recruitmentAbsoluteRank Z i ω)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨recruitment_absolute_rank_injective Z ω hinj,rfl⟩)

theorem recruitment_absolute_rank_comparison {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (ω : Ω) (hinj : Function.Injective (fun i => Z i ω)) (i j : Fin N) :
    recruitmentAbsoluteRank Z i ω < recruitmentAbsoluteRank Z j ω ↔ Z j ω < Z i ω := by
  constructor
  · intro h
    by_contra hn
    have hz : Z i ω ≤ Z j ω := le_of_not_gt hn
    rcases hz.eq_or_lt with he | he
    · exact (ne_of_lt h) (congrArg (fun k => recruitmentAbsoluteRank Z k ω) (hinj he))
    · have hr := recruitment_absolute_rank_strict_reverse Z ω i j he
      exact (not_lt_of_ge h.le) hr
  · exact fun h => recruitment_absolute_rank_strict_reverse Z ω j i h

end ProSto.Martingales
