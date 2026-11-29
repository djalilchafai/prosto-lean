import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! Source `pps-carac` (ii) ⇒ (i): a nondecreasing finite count vector
starting at zero is recovered by the partial sums of its increments. This
is the explicit finite-dimensional trajectory-law determination step. -/
open MeasureTheory
noncomputable section
namespace ProSto.Poisson

theorem pps_finite_adjacent_sub_sum (n : ℕ) (a : Fin (n+1) → ℕ) (hm : Monotone a) :
    (∑ i : Fin n, (a i.succ - a i.castSucc)) = a (Fin.last n) - a 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hp := ih (fun i : Fin (n+1) => a i.castSucc)
      (fun i j hij => hm (Fin.castSucc_le_castSucc_iff.mpr hij))
    change (∑ i : Fin n, ((fun j : Fin (n+1) => a j.castSucc) i.succ -
      (fun j : Fin (n+1) => a j.castSucc) i.castSucc)) +
        (a (Fin.last n).succ - a (Fin.last n).castSucc) = _
    rw [hp]
    have h0 := hm (Fin.zero_le (Fin.last n).castSucc)
    have h1 := hm (Fin.le_last (Fin.last n).castSucc)
    change (a (Fin.last n).castSucc - a 0) +
      (a (Fin.last (n+1)) - a (Fin.last n).castSucc) = a (Fin.last (n+1)) - a 0
    omega

def ppsSourceIncrementSums : (n : ℕ) → (Fin n → ℕ) → (Fin (n+1) → ℕ)
  | 0, _ => fun _ => 0
  | n+1, v => Fin.snoc (ppsSourceIncrementSums n (fun i => v i.castSucc)) (∑ i, v i)

theorem ppsSourceIncrementSums_measurable (n : ℕ) : Measurable (ppsSourceIncrementSums n) :=
  measurable_of_countable _

theorem ppsSourceIncrementSums_recovers (n : ℕ) (a : Fin (n+1) → ℕ)
    (hm : Monotone a) (h0 : a 0 = 0) :
    ppsSourceIncrementSums n (fun i => a i.succ - a i.castSucc) = a := by
  induction n with
  | zero =>
    funext i
    fin_cases i
    exact h0.symm
  | succ n ih =>
    have hp := ih (fun i : Fin (n+1) => a i.castSucc)
      (fun i j hij => hm (Fin.castSucc_le_castSucc_iff.mpr hij)) h0
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [ppsSourceIncrementSums, Fin.snoc_last]
      change (∑ j : Fin (n+1), (a j.succ - a j.castSucc)) = a (Fin.last (n+1))
      rw [pps_finite_adjacent_sub_sum (n+1) a hm, h0, Nat.sub_zero]
    · simp only [ppsSourceIncrementSums, Fin.snoc_castSucc]
      exact congrFun hp j

end ProSto.Poisson
