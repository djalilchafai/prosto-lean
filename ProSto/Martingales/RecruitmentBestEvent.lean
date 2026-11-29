import ProSto.Martingales.RecruitmentOrderPermutation

/-! The source event identity: a candidate is globally best exactly when
it is a record and no later candidate is a record. -/
noncomputable section
namespace ProSto.Martingales

theorem recruitment_best_record_future {Ω : Type*} {N : ℕ}
    (Z : Fin N → Ω → ℝ) (ω : Ω) (hinj : Function.Injective (fun i => Z i ω)) (i : Fin N) :
    recruitmentAbsoluteRankZero Z i ω=0 ↔
      recruitmentRelativeRankZero Z i ω=0 ∧
        ∀ j : Fin N, i<j → recruitmentRelativeRankZero Z j ω≠0 := by
  constructor
  · intro hi
    have hib := (recruitment_absolute_best_iff Z i ω).mp hi
    constructor
    · exact (recruitment_relative_record_iff Z i ω).mpr (fun j => hib _)
    · intro j hij hj
      have hrec := (recruitment_relative_record_iff Z j ω).mp hj ⟨i.val,hij⟩
      have he : Z i ω=Z j ω := le_antisymm hrec (hib j)
      exact (ne_of_lt hij) (hinj he)
  · rintro ⟨hirec,hfuture⟩
    let σ := recruitmentOrderPermutation Z ω hinj
    let j := σ.symm ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    have hj : recruitmentAbsoluteRankZero Z j ω=0 := congrArg Fin.val (σ.apply_symm_apply ⟨0, Nat.zero_lt_of_lt i.isLt⟩)
    have hjb := (recruitment_absolute_best_iff Z j ω).mp hj
    rcases lt_trichotomy j i with hji | hji | hij
    · have hrec := (recruitment_relative_record_iff Z i ω).mp hirec ⟨j.val,hji⟩
      have he : Z j ω=Z i ω := le_antisymm hrec (hjb i)
      exact False.elim ((ne_of_lt hji) (hinj he))
    · simpa only [hji] using hj
    · exact False.elim (hfuture j hij ((recruitment_relative_record_iff Z j ω).mpr (fun k => hjb _)))

end ProSto.Martingales
