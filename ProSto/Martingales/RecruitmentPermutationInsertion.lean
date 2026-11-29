import ProSto.Martingales.RecruitmentOrderPermutation
import Mathlib.GroupTheory.Perm.Fin

/-! Order-preserving insertion at the last arrival. This is the finite
combinatorics underlying the independence of the actual relative ranks. -/
noncomputable section
namespace ProSto.Martingales

def recruitmentLastInsertion {n : ℕ} (r : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (Fin.lastCases r (fun j => r.succAbove (σ j)))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => rfl
        | cast j => exact False.elim ((Fin.ne_succAbove r (σ j)) (by simpa using hij))
      | cast i =>
        induction j using Fin.lastCases with
        | last => exact False.elim ((Fin.succAbove_ne r (σ i)) (by simpa using hij))
        | cast j =>
          exact congrArg Fin.castSucc (σ.injective (Fin.succAbove_right_injective (p := r) (by simpa using hij)))
      , rfl⟩)

@[simp] theorem recruitmentLastInsertion_last {n : ℕ}
    (r : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    recruitmentLastInsertion r σ (Fin.last n)=r := by
  simp [recruitmentLastInsertion]

@[simp] theorem recruitmentLastInsertion_castSucc {n : ℕ}
    (r : Fin (n+1)) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    recruitmentLastInsertion r σ i.castSucc=r.succAbove (σ i) := by
  simp [recruitmentLastInsertion]

theorem recruitmentLastInsertion_bijective (n : ℕ) :
    Function.Bijective (fun p : Fin (n+1) × Equiv.Perm (Fin n) => recruitmentLastInsertion p.1 p.2) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · rintro ⟨r,σ⟩ ⟨s,τ⟩ h
    have hrs : r=s := by simpa using congrArg (fun e : Equiv.Perm (Fin (n+1)) => e (Fin.last n)) h
    subst s
    have hστ : σ=τ := Equiv.ext (fun i => Fin.succAbove_right_injective (p := r) (by
      simpa using congrArg (fun e : Equiv.Perm (Fin (n+1)) => e i.castSucc) h))
    subst τ
    rfl
  · simp [Fintype.card_perm, Nat.factorial_succ]

def recruitmentLastDecomposition (n : ℕ) :
    Equiv.Perm (Fin (n+1)) ≃ Fin (n+1) × Equiv.Perm (Fin n) :=
  (Equiv.ofBijective _ (recruitmentLastInsertion_bijective n)).symm

end ProSto.Martingales
