import ProSto.Basics.StableLevyFiniteStepCadlag
import ProSto.Basics.StableLevyJ1FiniteJumpPaths
import ProSto.Basics.StableLevyFiniteCumulativeVectors
import Mathlib.Data.Finset.Sort

/-! Exact marked-jump representation of the actual finite-cut floor
approximation. Initial and terminal jumps are treated by their actual
order positions, without assuming the representation as a contract. -/
open Set Filter
open scoped Topology ENNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyFiniteCutCount (K : Finset StableLevyJ1Time) : ℕ := K.card-1

def stableLevyFiniteCutOrder (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K) :
    Fin (stableLevyFiniteCutCount K+1) ≃o K := K.orderIsoOfFin (by
  have hp := Finset.card_pos.mpr (show K.Nonempty from ⟨0,h0⟩)
  unfold stableLevyFiniteCutCount
  omega)

def stableLevyFiniteCutTime (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (j : Fin (stableLevyFiniteCutCount K+1)) : StableLevyJ1Time := (stableLevyFiniteCutOrder K h0 j).val

theorem stableLevyFiniteCutTime_zero (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K) : stableLevyFiniteCutTime K h0 0 = 0 := by
  let q : K := ⟨0,h0⟩
  have hh := (stableLevyFiniteCutOrder K h0).monotone (Fin.zero_le ((stableLevyFiniteCutOrder K h0).symm q))
  rw [OrderIso.apply_symm_apply] at hh
  exact le_antisymm hh bot_le

theorem stableLevyFiniteStep_jump_representation (K : Finset StableLevyJ1Time) (h0 : 0 ∈ K)
    (f : StableLevyJ1Time → ℝ) (t : StableLevyJ1Time) :
    f (stableLevyFiniteCutFloor K h0 t) = f 0+
      ∑ i : Fin (stableLevyFiniteCutCount K),
        (f (stableLevyFiniteCutTime K h0 i.succ)-f (stableLevyFiniteCutTime K h0 i.castSucc))*
          stableLevyJ1CutJump (stableLevyFiniteCutTime K h0 i.succ) t := by
  let n := stableLevyFiniteCutCount K
  let O := stableLevyFiniteCutOrder K h0
  let u := stableLevyFiniteCutTime K h0
  let q : Fin (n+1) := O.symm ⟨stableLevyFiniteCutFloor K h0 t,(stableLevyFiniteCutFloor_mem K h0 t).1⟩
  have hq : u q = stableLevyFiniteCutFloor K h0 t := congrArg Subtype.val (O.apply_symm_apply _)
  have hu0 : u 0 = 0 := stableLevyFiniteCutTime_zero K h0
  have hcut (i : Fin n) : stableLevyJ1CutJump (u i.succ) t = if i.val < q.val then 1 else 0 := by
    by_cases hi : i.val < q.val
    · have hfin : i.succ ≤ q := by change i.val+1 ≤ q.val;omega
      have hh : u i.succ ≤ u q := O.monotone hfin
      have hit : u i.succ ≤ t := hh.trans (hq ▸ (stableLevyFiniteCutFloor_mem K h0 t).2)
      simp only [stableLevyJ1CutJump,ite_eq_right (not_lt.mpr hit),ite_eq_left hi]
    · have hit : t < u i.succ := by
        by_contra hh
        have hle := stableLevyFiniteCutFloor_greatest K h0 t (u i.succ) (O i.succ).property (not_lt.mp hh)
        rw [← hq] at hle
        have hsub : O i.succ ≤ O q := hle
        have hfin : i.succ ≤ q := by simpa only [OrderIso.symm_apply_apply] using O.symm.monotone hsub
        have hval : i.val+1 ≤ q.val := hfin
        omega
      simp only [stableLevyJ1CutJump,ite_eq_left hit,ite_eq_right hi]
  have hsum : (∑ i : Fin n,(f (u i.succ)-f (u i.castSucc))*stableLevyJ1CutJump (u i.succ) t) =
      stableLevyCumulativeVector (fun i : Fin n => f (u i.succ)-f (u i.castSucc)) q := by
    simp_rw [hcut]
    unfold stableLevyCumulativeVector stableLevyCumulativeIndices
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> simp
  change f (stableLevyFiniteCutFloor K h0 t) = f 0+∑ i : Fin n,(f (u i.succ)-f (u i.castSucc))*stableLevyJ1CutJump (u i.succ) t
  rw [hsum,stableLevyCumulativeVector_telescope (fun j => f (u j)) q,hq,hu0]
  ring

end ProSto.Basics
