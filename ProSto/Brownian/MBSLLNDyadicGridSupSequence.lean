import ProSto.Brownian.MBSLLNDyadicGridFamily
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Increasing finite dyadic block suprema

This module defines the finite-grid squared ratio maxima on the dyadic block.
The inclusion of level `m` into level `m+1` is by sending grid index `j` to
`2j`, matching the source's nested dense grids before monotone convergence.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ProSto.Brownian

noncomputable section

/-- Squared ratio at an index in the level-`m` grid, set to zero below the
dyadic block. -/
def dyadicGridBlockValue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (n m k : ℕ) (ω : Ω) : ℝ≥0∞ :=
  if 2 ^ (m - 1) ≤ k then
    let t := dyadicBlockGridTime n m k
    ENNReal.ofReal ((brownianMeasurableModification hB t ω / (t : ℝ)) ^ 2)
  else 0

/-- Maximum squared ratio over all level-`m` times up to `2^(n+1)`. -/
def dyadicGridBlockSup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (n m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ k : ℕ, if k ≤ 2 ^ m then
    dyadicGridBlockValue hB n m k ω else 0

theorem dyadicBlockGridTime_nested (n m k : ℕ) :
    dyadicBlockGridTime n m k = dyadicBlockGridTime n (m + 1) (2 * k) := by
  simp [dyadicBlockGridTime, pow_succ]
  congr 1
  ring

theorem dyadicGridBlockSup_monotone
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (n : ℕ) :
    Monotone (dyadicGridBlockSup hB n) := by
  apply monotone_nat_of_le_succ
  intro m ω
  unfold dyadicGridBlockSup
  apply iSup_le
  intro k
  by_cases hk : k ≤ 2 ^ m
  · have hk' : 2 * k ≤ 2 ^ (m + 1) := by
      rw [pow_succ]
      omega
    rw [ite_eq_left hk]
    apply le_iSup_of_le (2 * k)
    rw [ite_eq_left hk']
    by_cases hblock : 2 ^ (m - 1) ≤ k
    · have hblock' : 2 ^ ((m + 1) - 1) ≤ 2 * k := by
        by_cases hm0 : m = 0
        · subst m
          norm_num at hblock ⊢
          omega
        · have hpow : 2 ^ ((m + 1) - 1) = 2 ^ m :=
            congrArg (fun j : ℕ => (2 : ℕ) ^ j) (by omega)
          have hdouble : 2 ^ m = 2 * 2 ^ (m - 1) := by
            have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
            calc
              2 ^ m = 2 ^ ((m - 1) + 1) := by rw [hm_sub]
              _ = 2 ^ (m - 1) * 2 := by rw [pow_succ]
              _ = 2 * 2 ^ (m - 1) := by ring
          rw [hpow, hdouble]
          exact Nat.mul_le_mul_left 2 hblock
      have hval : dyadicGridBlockValue hB n m k ω =
          dyadicGridBlockValue hB n (m + 1) (2 * k) ω := by
        unfold dyadicGridBlockValue
        simp only [ite_eq_left hblock, ite_eq_left hblock']
        conv_lhs => rw [dyadicBlockGridTime_nested]
      exact le_of_eq hval
    · have hblock' : ¬ 2 ^ ((m + 1) - 1) ≤ 2 * k := by
        by_cases hm0 : m = 0
        · subst m
          norm_num at hblock ⊢
          omega
        · have hpow : 2 ^ ((m + 1) - 1) = 2 ^ m :=
            congrArg (fun j : ℕ => (2 : ℕ) ^ j) (by omega)
          have hdouble : 2 ^ m = 2 * 2 ^ (m - 1) := by
            have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
            calc
              2 ^ m = 2 ^ ((m - 1) + 1) := by rw [hm_sub]
              _ = 2 ^ (m - 1) * 2 := by rw [pow_succ]
              _ = 2 * 2 ^ (m - 1) := by ring
          rw [hpow, hdouble]
          intro hle
          have hlt : k < 2 ^ (m - 1) := Nat.lt_of_not_ge hblock
          omega
      have hval : dyadicGridBlockValue hB n m k ω =
          dyadicGridBlockValue hB n (m + 1) (2 * k) ω := by
        unfold dyadicGridBlockValue
        simp only [ite_eq_right hblock, ite_eq_right hblock']
      exact le_of_eq hval
  · rw [ite_eq_right hk]
    exact (bot_le : (0 : ℝ≥0∞) ≤ _)

theorem measurable_dyadicGridBlockValue
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (n m k : ℕ) : Measurable (dyadicGridBlockValue hB n m k) := by
  by_cases h : 2 ^ (m - 1) ≤ k
  · change Measurable (fun ω => if 2 ^ (m - 1) ≤ k then ENNReal.ofReal
        ((brownianMeasurableModification hB (dyadicBlockGridTime n m k) ω /
          (dyadicBlockGridTime n m k : ℝ)) ^ 2) else 0)
    simp only [ite_eq_left h]
    have hcoord := measurable_brownianMeasurableModification hB (dyadicBlockGridTime n m k)
    have houter : Measurable (fun x : ℝ => ENNReal.ofReal
        ((x / (dyadicBlockGridTime n m k : ℝ)) ^ 2)) := by fun_prop
    simpa only [Function.comp_def] using houter.comp hcoord
  · change Measurable (fun ω => if 2 ^ (m - 1) ≤ k then
      ENNReal.ofReal ((brownianMeasurableModification hB
        (dyadicBlockGridTime n m k) ω / (dyadicBlockGridTime n m k : ℝ)) ^ 2)
      else 0)
    simpa only [ite_eq_right h] using measurable_const

theorem measurable_dyadicGridBlockSup
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (n m : ℕ) : Measurable (dyadicGridBlockSup hB n m) := by
  apply Measurable.iSup
  intro k
  change Measurable (fun ω => if k ≤ 2 ^ m then
    dyadicGridBlockValue hB n m k ω else 0)
  by_cases hk : k ≤ 2 ^ m
  · simpa only [ite_eq_left hk] using measurable_dyadicGridBlockValue hB n m k
  · simpa only [ite_eq_right hk] using measurable_const

end

end ProSto.Brownian
