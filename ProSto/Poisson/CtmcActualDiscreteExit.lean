import ProSto.Poisson.CtmcActualEmbeddedIndices
import ProSto.Markov.FiniteSetPositiveHit

/-! The printed recursion U_(n+1)=inf{m>U_n:Z_m!=Z_(U_n)} is proved
for the actual prefix-count indices, with the empty-set/infinite convention.
The embedded intervals are genuinely constant-state intervals. -/
open MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

theorem sourceCtmcChangeCount_zero_iff_constant {E : Type*} (z : ℕ  →  E) (m : ℕ) :
    sourceCtmcChangeCount z m=0  ↔  ∀ j,j ≤ m  →  z j=z 0 := by
  refine ⟨sourceCtmc_state_constant_of_zero_changes z m,?_⟩
  intro h
  apply (sourceCtmcChangeCount_zero_iff z m).mpr
  intro j hj
  exact (h (j+1) (by omega)).trans (h j (by omega)).symm

def sourceCtmcFirstExitIndex {E : Type*} (z : ℕ  →  E) : WithTop ℕ :=
  match actualFirstPositiveSetHit {y | y  ≠  z 0} z with
  | none => ⊤
  | some m => m

theorem sourceCtmcFirstExitIndex_le_iff {E : Type*} (z : ℕ  →  E) (m : ℕ) :
    sourceCtmcFirstExitIndex z  ≤  (m : WithTop ℕ)  ↔  1 ≤ sourceCtmcChangeCount z m := by
  have he : sourceCtmcFirstExitIndex z  ≤  (m : WithTop ℕ)  ↔ 
      ∃ j : ℕ,0 < j  ∧  j ≤ m  ∧  z j ≠ z 0 := by
    cases hx : actualFirstPositiveSetHit {y | y ≠ z 0} z with
    | none =>
      have hs := actualFirstPositiveSetHit_spec {y | y ≠ z 0} z
      rw [hx] at hs
      have hnone : ¬ ∃ j : ℕ,0 < j ∧ j ≤ m ∧ z j ≠ z 0 := by
        rintro ⟨j,hj,_,hne⟩
        exact hs j hj hne
      simp [sourceCtmcFirstExitIndex,hx,hnone]
    | some u =>
      have hs := actualFirstPositiveSetHit_spec {y | y ≠ z 0} z
      rw [hx] at hs
      simp only [sourceCtmcFirstExitIndex,hx]
      change (u : WithTop ℕ) ≤ (m : WithTop ℕ) ↔ _
      constructor
      · intro hu
        exact ⟨u,hs.1,WithTop.coe_le_coe.mp hu,hs.2.1⟩
      · rintro ⟨j,hj,hjm,hne⟩
        refine WithTop.coe_le_coe.mpr (show u ≤ m from ?_)
        by_contra hn
        exact hs.2.2 j hj (by omega) hne
  rw [he]
  constructor
  · rintro ⟨j,hj,hjm,hne⟩
    by_contra hn
    have hz : sourceCtmcChangeCount z m=0 := by omega
    exact hne ((sourceCtmcChangeCount_zero_iff_constant z m).mp hz j hjm)
  · intro hn
    by_contra hh
    have hconst : ∀ j,j ≤ m  →  z j=z 0 := by
      intro j hj
      by_cases hj0 : j=0
      · simp [hj0]
      · by_contra hne
        exact hh ⟨j,by omega,hj,hne⟩
    have hz := (sourceCtmcChangeCount_zero_iff_constant z m).mpr hconst
    omega

theorem sourceCtmcWithTopNat_eq_of_le_iff (s t : WithTop ℕ)
    (h : ∀ m : ℕ,s ≤ (m : WithTop ℕ)  ↔  t ≤ (m : WithTop ℕ)) : s=t := by
  apply le_antisymm
  · cases t with
    | top => exact le_top
    | coe m => exact (h m).mpr le_rfl
  · cases s with
    | top => exact le_top
    | coe m => exact (h m).mp le_rfl

theorem sourceCtmcEmbeddedIndex_one {E : Type*} (z : ℕ  →  E) :
    sourceCtmcEmbeddedIndex z 1=sourceCtmcFirstExitIndex z := by
  apply sourceCtmcWithTopNat_eq_of_le_iff
  intro m
  rw [sourceCtmcEmbeddedIndex_le_iff,sourceCtmcFirstExitIndex_le_iff]

/-- Actual next-exit recursion on every finite current-exit fiber. -/
theorem sourceCtmcEmbeddedIndex_next {E : Type*} (z : ℕ  →  E) (n u : ℕ)
    (hu : sourceCtmcEmbeddedIndex z n=(u : WithTop ℕ)) :
    sourceCtmcEmbeddedIndex z (n+1)=(u : WithTop ℕ)+sourceCtmcFirstExitIndex (fun j => z (u+j)) := by
  have hc := sourceCtmcEmbeddedIndex_count z n u hu
  apply sourceCtmcWithTopNat_eq_of_le_iff
  intro m
  by_cases hum : u ≤ m
  · have hsplit := sourceCtmcChangeCount_add z u (m-u)
    rw [Nat.add_sub_of_le hum,hc] at hsplit
    have hadd : (u : WithTop ℕ)+sourceCtmcFirstExitIndex (fun j => z (u+j))  ≤  (m : WithTop ℕ)  ↔ 
        sourceCtmcFirstExitIndex (fun j => z (u+j))  ≤  (m-u : ℕ) := by
      cases h : sourceCtmcFirstExitIndex (fun j => z (u+j)) with
      | top => simp
      | coe v =>
        change ((u+v : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ) ↔
          (v : WithTop ℕ) ≤ ((m-u : ℕ) : WithTop ℕ)
        norm_cast
        omega
    rw [hadd,sourceCtmcEmbeddedIndex_le_iff,sourceCtmcFirstExitIndex_le_iff,hsplit]
    omega
  · have hleft : ¬sourceCtmcEmbeddedIndex z (n+1) ≤ (m : WithTop ℕ) := by
      intro hm
      have hle := (sourceCtmcEmbeddedIndex_monotone z (show n ≤ n+1 by omega)).trans hm
      rw [hu] at hle
      exact hum (WithTop.coe_le_coe.mp hle)
    have hright : ¬(u : WithTop ℕ)+sourceCtmcFirstExitIndex (fun j => z (u+j))  ≤  (m : WithTop ℕ) := by
      intro hm
      have hle : (u : WithTop ℕ) ≤ (u : WithTop ℕ)+sourceCtmcFirstExitIndex (fun j => z (u+j)) :=
        le_add_of_nonneg_right bot_le
      exact hum (WithTop.coe_le_coe.mp (hle.trans hm))
    exact iff_of_false hleft hright

theorem sourceCtmcEmbeddedIndex_strict_of_finite_next {E : Type*} (z : ℕ  →  E) (n u v : ℕ)
    (hu : sourceCtmcEmbeddedIndex z n=(u : WithTop ℕ))
    (hv : sourceCtmcEmbeddedIndex z (n+1)=(v : WithTop ℕ)) : u < v := by
  have hle := sourceCtmcEmbeddedIndex_monotone z (show n ≤ n+1 by omega)
  rw [hu,hv] at hle
  have hco := sourceCtmcEmbeddedIndex_count z n u hu
  have hcn := sourceCtmcEmbeddedIndex_count z (n+1) v hv
  have hle' : u ≤ v := WithTop.coe_le_coe.mp hle
  by_contra hn
  have he : u=v := by omega
  rw [he] at hco
  omega

theorem sourceCtmcEmbeddedIndex_constant_before_next {E : Type*} (z : ℕ  →  E) (n u j : ℕ)
    (hu : sourceCtmcEmbeddedIndex z n=(u : WithTop ℕ)) (huj : u ≤ j)
    (hj : (j : WithTop ℕ) < sourceCtmcEmbeddedIndex z (n+1)) : z j=z u := by
  have hc := sourceCtmcEmbeddedIndex_count z n u hu
  have hle := sourceCtmcChangeCount_monotone z huj
  have hlt : ¬ n+1 ≤ sourceCtmcChangeCount z j := by
    intro h
    exact hj.not_ge ((sourceCtmcEmbeddedIndex_le_iff z (n+1) j).mpr h)
  have hcount : sourceCtmcChangeCount z j=n := by omega
  have hsplit := sourceCtmcChangeCount_add z u (j-u)
  rw [Nat.add_sub_of_le huj,hc,hcount] at hsplit
  have hz : sourceCtmcChangeCount (fun k => z (u+k)) (j-u)=0 := by omega
  have he := sourceCtmc_state_constant_of_zero_changes _ _ hz (j-u) le_rfl
  simpa [Nat.add_sub_of_le huj] using he

theorem sourceCtmcEmbeddedIndex_endpoint_change {E : Type*} (z : ℕ → E) (n v : ℕ)
    (hn : 0 < n) (hv : sourceCtmcEmbeddedIndex z n=(v : WithTop ℕ)) :
    0 < v ∧ z v ≠ z (v-1) := by
  classical
  have hs := sourceCtmcEmbeddedIndex_spec z n v hv
  have hc := sourceCtmcEmbeddedIndex_count z n v hv
  cases v with
  | zero => simp at hs; omega
  | succ v =>
    refine ⟨by omega,?_⟩
    have hprev := hs.2 v (by omega)
    rw [sourceCtmcChangeCount_succ] at hc
    by_contra he
    simp only [Nat.add_sub_cancel] at he
    rw [ite_eq_right (not_not.mpr he),add_zero] at hc
    omega

theorem sourceCtmcEmbeddedIndex_next_state_ne {E : Type*} (z : ℕ → E) (n u v : ℕ)
    (hu : sourceCtmcEmbeddedIndex z n=(u : WithTop ℕ))
    (hv : sourceCtmcEmbeddedIndex z (n+1)=(v : WithTop ℕ)) : z v ≠ z u := by
  have hstrict := sourceCtmcEmbeddedIndex_strict_of_finite_next z n u v hu hv
  have hconst := sourceCtmcEmbeddedIndex_constant_before_next z n u (v-1) hu (by omega)
    (by rw [hv]; exact_mod_cast (show v-1 < v by omega))
  have hchange := (sourceCtmcEmbeddedIndex_endpoint_change z (n+1) v (by omega) hv).2
  exact fun he => hchange (he.trans hconst.symm)

end ProSto.Poisson
