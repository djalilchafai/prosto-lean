import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor

/-! Actual nonnegative-time grids, their three-increment clock, and the
floor cell containing ANY real nonnegative time, including time zero. -/
open Filter
open scoped NNReal Topology
noncomputable section
namespace ProSto.Brownian

def brownianNowhereCount (m : ℕ) : ℕ := 4^m

def brownianNowhereMesh (m : ℕ) : ℝ≥0 := (1/4)^m

def brownianNowhereGrid (m k : ℕ) : ℝ≥0 := k*brownianNowhereMesh m

def brownianNowhereClock (m k : ℕ) (i : Fin 4) : ℝ≥0 := brownianNowhereGrid m (k+i.val+1)

def brownianNowhereCell (m : ℕ) (s : ℝ≥0) : ℕ := ⌊(s : ℝ)*(brownianNowhereCount m : ℝ)⌋₊

lemma brownianNowhereCount_pos (m : ℕ) : 0<brownianNowhereCount m := Nat.pow_pos (by norm_num)
lemma brownianNowhereMesh_pos (m : ℕ) : 0<brownianNowhereMesh m := pow_pos (by norm_num) _

lemma brownianNowhereCount_mesh (m : ℕ) :
    (brownianNowhereCount m : ℝ)*brownianNowhereMesh m=1 := by
  simp only [brownianNowhereCount,brownianNowhereMesh,Nat.cast_pow,Nat.cast_ofNat,NNReal.coe_pow,
    NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  rw [←mul_pow]
  norm_num

lemma brownianNowhereMesh_sqrt (m : ℕ) : Real.sqrt (brownianNowhereMesh m : ℝ)=(1/2 : ℝ)^m := by
  simp only [brownianNowhereMesh,NNReal.coe_pow,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  have hs : ((1/2 : ℝ)^m)^2=(1/4 : ℝ)^m := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  rw [←hs,Real.sqrt_sq (by positivity)]

lemma brownianNowhereMesh_tendsto : Tendsto (fun m => (brownianNowhereMesh m : ℝ)) atTop (𝓝 0) := by
  simp only [brownianNowhereMesh,NNReal.coe_pow,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma brownianNowhereGrid_monotone (m : ℕ) : Monotone (brownianNowhereGrid m) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (by positivity)

lemma brownianNowhereGrid_succ (m k : ℕ) :
    brownianNowhereGrid m (k+1)=brownianNowhereGrid m k+brownianNowhereMesh m := by
  simp only [brownianNowhereGrid,Nat.cast_add,Nat.cast_one]
  ring

lemma brownianNowhereClock_monotone (m k : ℕ) : Monotone (brownianNowhereClock m k) := by
  intro i j hij
  have hv : i.val≤j.val := hij
  exact brownianNowhereGrid_monotone m (by omega)

lemma brownianNowhereClock_gap (m k : ℕ) (i : Fin 3) :
    brownianNowhereClock m k i.succ-brownianNowhereClock m k i.castSucc=brownianNowhereMesh m := by
  have he : brownianNowhereClock m k i.succ=
      brownianNowhereGrid m (k+i.val+1+1) := by congr 1 <;> omega
  rw [he,brownianNowhereGrid_succ]
  change (brownianNowhereGrid m (k+i.val+1)+brownianNowhereMesh m)-brownianNowhereGrid m (k+i.val+1)=_
  exact add_tsub_cancel_left (brownianNowhereGrid m (k+i.val+1)) (brownianNowhereMesh m)

lemma brownianNowhereCell_bounds (m : ℕ) (s : ℝ≥0) :
    (brownianNowhereCell m s : ℝ)*brownianNowhereMesh m≤s ∧
    (s : ℝ)<((brownianNowhereCell m s : ℝ)+1)*brownianNowhereMesh m := by
  have hn := brownianNowhereCount_mesh m
  have hh : (0 : ℝ)<brownianNowhereMesh m := brownianNowhereMesh_pos m
  constructor
  · have h := mul_le_mul_of_nonneg_right (Nat.floor_le (show 0≤(s : ℝ)*(brownianNowhereCount m : ℝ) by positivity)) hh.le
    simpa only [brownianNowhereCell,mul_assoc,hn,mul_one] using h
  · have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((s : ℝ)*(brownianNowhereCount m : ℝ))) hh
    simpa only [brownianNowhereCell,mul_assoc,hn,mul_one] using h

lemma brownianNowhereCell_count_bound (m K : ℕ) (s : ℝ≥0) (hs : s≤K) :
    brownianNowhereCell m s≤K*brownianNowhereCount m := by
  have hf := Nat.floor_le (show 0≤(s : ℝ)*(brownianNowhereCount m : ℝ) by positivity)
  have hh := mul_le_mul_of_nonneg_right (show (s : ℝ)≤(K : ℝ) from hs)
    (show 0≤(brownianNowhereCount m : ℝ) from Nat.cast_nonneg _)
  exact_mod_cast hf.trans hh

end ProSto.Brownian
