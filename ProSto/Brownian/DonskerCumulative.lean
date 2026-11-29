import Mathlib

/-! The continuous cumulative-sum map which takes the jointly convergent
increment coordinates to the printed position coordinates. -/
open scoped Topology
noncomputable section
namespace ProSto.Brownian

def donskerCumulative : (k : ℕ) → (Fin k → ℝ) → (Fin k → ℝ)
  | 0, x => x
  | k+1, x => Fin.cases (x 0) (fun i => x 0 + donskerCumulative k (Fin.tail x) i)

theorem donskerCumulative_continuous (k : ℕ) : Continuous (donskerCumulative k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
    have htail : Continuous (fun x : Fin (k+1) → ℝ => donskerCumulative k (Fin.tail x)) :=
      ih.comp (continuous_pi (fun i => continuous_apply i.succ))
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_apply 0
    | succ i => exact (continuous_apply 0).add ((continuous_apply i).comp htail)

theorem donskerCumulative_adjacent (k : ℕ) (f : Fin (k+1) → ℝ) :
    donskerCumulative k (fun i => f i.succ - f i.castSucc) = fun i => f i.succ - f 0 := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change (f (0 : Fin (k+1)).succ - f (0 : Fin (k+1)).castSucc) +
        donskerCumulative k (Fin.tail (fun j : Fin (k+1) => f j.succ - f j.castSucc)) i =
          f i.succ.succ - f 0
      have he : Fin.tail (fun j : Fin (k+1) => f j.succ - f j.castSucc) =
          (fun j : Fin k => (fun a => f a.succ) j.succ - (fun a => f a.succ) j.castSucc) := by
        funext j
        simp only [Fin.tail, Fin.succ_castSucc]
      rw [he, ih (fun a => f a.succ)]
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Fin.succ_zero_eq_one, Fin.castSucc_zero]
      ring

end ProSto.Brownian
