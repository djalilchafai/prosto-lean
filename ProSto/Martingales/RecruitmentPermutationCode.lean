import ProSto.Martingales.RecruitmentPermutationInsertion
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin

/-! The insertion code records, at each arrival, the number of previous
absolute ranks smaller than the current one. -/
noncomputable section
namespace ProSto.Martingales

def recruitmentPermutationCode {N : ℕ} (σ : Equiv.Perm (Fin N))
    (i : Fin N) : Fin (i.val+1) := by
  classical
  exact ⟨(Finset.univ.filter (fun j : Fin i.val => σ ⟨j.val, j.isLt.trans i.isLt⟩ < σ i)).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_le_card (Finset.filter_subset
      (fun j : Fin i.val => σ ⟨j.val, j.isLt.trans i.isLt⟩ < σ i) Finset.univ))⟩

theorem recruitmentPermutationCode_last {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) :
    recruitmentPermutationCode σ (Fin.last n)=σ (Fin.last n) := by
  classical
  apply Fin.ext
  change (Finset.univ.filter (fun j : Fin n => σ j.castSucc < σ (Fin.last n))).card = (σ (Fin.last n)).val
  have hs := Fin.sum_univ_castSucc (fun j : Fin (n+1) => if σ j < σ (Fin.last n) then (1 : ℕ) else 0)
  simp only [lt_self_iff_false, ↓reduceIte, add_zero] at hs
  have he := Equiv.sum_comp σ (fun j => if j < σ (Fin.last n) then (1 : ℕ) else 0)
  have hc : (Finset.univ.filter (fun j : Fin (n+1) => j < σ (Fin.last n))).card = (σ (Fin.last n)).val := by
    simpa only [Fin.lt_def, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt (σ (Fin.last n)).isLt)]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter] at hc ⊢
  exact hs.symm.trans (he.trans hc)

theorem recruitmentPermutationCode_insertion_old {n : ℕ}
    (r : Fin (n+1)) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    recruitmentPermutationCode (recruitmentLastInsertion r σ) i.castSucc = recruitmentPermutationCode σ i := by
  classical
  apply Fin.ext
  change (Finset.univ.filter (fun j : Fin i.val =>
    recruitmentLastInsertion r σ (⟨j.val,j.isLt.trans i.isLt⟩ : Fin n).castSucc <
      recruitmentLastInsertion r σ i.castSucc)).card = _
  simp only [recruitmentLastInsertion_castSucc, Fin.succAbove_lt_succAbove_iff]
  rfl

theorem recruitmentPermutationCode_injective (N : ℕ) :
    Function.Injective (recruitmentPermutationCode (N := N)) := by
  induction N with
  | zero => intro σ τ _; exact Subsingleton.elim _ _
  | succ n ih =>
    intro σ τ h
    obtain ⟨⟨r,σ'⟩,rfl⟩ := (recruitmentLastInsertion_bijective n).surjective σ
    obtain ⟨⟨s,τ'⟩,rfl⟩ := (recruitmentLastInsertion_bijective n).surjective τ
    have hrs : r=s := by
      simpa only [recruitmentPermutationCode_last, recruitmentLastInsertion_last] using congrFun h (Fin.last n)
    subst s
    have hστ : σ'=τ' := ih (funext (fun i => by
      simpa only [recruitmentPermutationCode_insertion_old] using congrFun h i.castSucc))
    subst τ'
    rfl

theorem recruitment_rank_code_card (N : ℕ) :
    Fintype.card (∀ i : Fin N, Fin (i.val+1))=N.factorial := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  induction N with
  | zero => simp
  | succ n ih => simpa only [Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last,
      Nat.factorial_succ, Nat.mul_comm] using congrArg (fun x => x*(n+1)) ih

theorem recruitmentPermutationCode_bijective (N : ℕ) :
    Function.Bijective (recruitmentPermutationCode (N := N)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨recruitmentPermutationCode_injective N, by
    simp only [Fintype.card_perm, Fintype.card_fin, recruitment_rank_code_card]⟩

end ProSto.Martingales
