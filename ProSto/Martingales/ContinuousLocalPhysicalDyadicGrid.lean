import Mathlib

/-! Actual physical-time dyadic grids, shared across all horizons. Integer
horizons use integer multiples of their lengths, so their left sums agree
exactly on overlapping intervals. -/
open MeasureTheory Set Filter
open scoped NNReal Topology
namespace ProSto.Martingales
noncomputable section

def continuousLocal_physicalDyadicTime (n i : ℕ) : ℝ≥0 := (i : ℝ≥0)/(2 : ℝ≥0)^n

lemma continuousLocal_physicalDyadicTime_mono (n : ℕ) :
    Monotone (continuousLocal_physicalDyadicTime n) := by
  intro i j hij
  unfold continuousLocal_physicalDyadicTime
  gcongr

lemma continuousLocal_physicalDyadicTime_zero (n : ℕ) : continuousLocal_physicalDyadicTime n 0=0 := by
  simp [continuousLocal_physicalDyadicTime]

lemma continuousLocal_physicalDyadicTime_refine (n m i : ℕ) :
    continuousLocal_physicalDyadicTime (n+m) (i*(2 : ℕ)^m)=continuousLocal_physicalDyadicTime n i := by
  unfold continuousLocal_physicalDyadicTime
  push_cast
  rw [pow_add]
  field_simp

lemma continuousLocal_physicalDyadicTime_integer_horizon (n T : ℕ) :
    continuousLocal_physicalDyadicTime n (T*(2 : ℕ)^n)=(T : ℝ≥0) := by
  simp [continuousLocal_physicalDyadicTime,show (2 : ℝ≥0)^n ≠ 0 from pow_ne_zero _ (by norm_num)]

lemma continuousLocal_physicalDyadic_parent_gap (n m i : ℕ) :
    0 ≤ (continuousLocal_physicalDyadicTime (n+m) i : ℝ)-
      (continuousLocal_physicalDyadicTime n (i/(2 : ℕ)^m) : ℝ) ∧
    (continuousLocal_physicalDyadicTime (n+m) i : ℝ)-
      (continuousLocal_physicalDyadicTime n (i/(2 : ℕ)^m) : ℝ) < 1/(2 : ℝ)^n := by
  have hr : 0 < (2 : ℕ)^m := by positivity
  have hrem : ((i%(2 : ℕ)^m : ℕ) : ℝ) < (2 : ℝ)^m := by exact_mod_cast Nat.mod_lt i hr
  have hdecomp : (i : ℝ)=((i/(2 : ℕ)^m : ℕ) : ℝ)*(2 : ℝ)^m+((i%(2 : ℕ)^m : ℕ) : ℝ) := by
    have he : i=(i/(2 : ℕ)^m)*(2 : ℕ)^m+i%(2 : ℕ)^m := by
      simpa only [Nat.mul_comm] using (Nat.div_add_mod i ((2 : ℕ)^m)).symm
    exact_mod_cast he
  have hgap : (continuousLocal_physicalDyadicTime (n+m) i : ℝ)-
      (continuousLocal_physicalDyadicTime n (i/(2 : ℕ)^m) : ℝ)=
        ((i%(2 : ℕ)^m : ℕ) : ℝ)/(2 : ℝ)^(n+m) := by
    unfold continuousLocal_physicalDyadicTime
    push_cast
    rw [pow_add]
    field_simp
    nlinarith [hdecomp]
  rw [hgap]
  refine ⟨by positivity,?_⟩
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2^(n+m))).2
  rw [pow_add]
  field_simp
  exact hrem

end
end ProSto.Martingales
