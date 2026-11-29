import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Coupon collector: the tail bound (exam 2025–2026, problem, question 2(b))

Source: `examen-prosto-2025-2026.tex`, lines 242–256 (question) and 558–570
(solution).

The i.i.d. uniform sequence `(Z_n)_{n ≥ 1}` with values in `{1,…,d}` is
represented by `Z : ℕ → Ω → Fin d`, where `Z k` stands for `Z_{k+1}` and the value
`j : Fin d` stands for `j+1`. Thus `{Z_1,…,Z_n} = {Z 0,…,Z (n-1)}` and
`T = inf{n ≥ 1 : {Z_1,…,Z_n} = {1,…,d}}` (in `ℕ∞`, `inf ∅ = ∞`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

noncomputable section
namespace ProSto.Markov

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- The coupon collector time `T = inf{n ≥ 1 : {Z_1,…,Z_n} = {1,…,d}}`. -/
def exam2526CouponTime (Z : ℕ → Ω → Fin d) (ω : Ω) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : 1 ≤ n ∧ ∀ i, ∃ k < n, Z k ω = i), (n : ℕ∞)

/-- The hint's events `A_i = ⋂_{1 ≤ k ≤ m} {Z_k ≠ i}`. -/
def exam2526CouponMiss (Z : ℕ → Ω → Fin d) (m : ℕ) (i : Fin d) : Set Ω :=
  ⋂ k ∈ Finset.range m, Z k ⁻¹' {i}ᶜ

/-- `{T > m} = ⋃_i A_i` (first equality of the solution, line 562). -/
theorem exam2526_coupon_tail_eq_union (hd : 1 ≤ d) (Z : ℕ → Ω → Fin d) (m : ℕ) :
    {ω | (m : ℕ∞) < exam2526CouponTime Z ω} = ⋃ i, exam2526CouponMiss Z m i := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exam2526CouponMiss, Set.mem_iInter,
    Finset.mem_range, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    by_contra hcov
    simp only [not_exists, not_forall, not_not] at hcov
    -- covered at time m
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      obtain ⟨k, hk, _⟩ := hcov ⟨0, hd⟩
      exact absurd hk (Nat.not_lt_zero _)
    · have hle : exam2526CouponTime Z ω ≤ m :=
        iInf₂_le m ⟨hm, fun i => by obtain ⟨k, hk, h⟩ := hcov i; exact ⟨k, hk, h⟩⟩
      exact absurd h (not_lt.mpr hle)
  · rintro ⟨i, hi⟩
    have hge : ((m + 1 : ℕ) : ℕ∞) ≤ exam2526CouponTime Z ω := by
      refine le_iInf₂ (fun n hn => ?_)
      by_contra hlt
      have hnm : n ≤ m := by
        have : (n : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := lt_of_not_ge hlt
        have := ENat.natCast_lt_natCast.mp this
        omega
      obtain ⟨k, hk, hz⟩ := hn.2 i
      exact hi k (by omega) hz
    calc (m : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self m
      _ ≤ _ := hge

variable (P : Measure Ω) [IsProbabilityMeasure P]

/-- Solution, lines 564–566: `P(Z_k ≠ i) = 1 - 1/d` and, by independence,
`P(A_i) = (1 - 1/d)^m`. -/
theorem exam2526_coupon_miss_prob (Z : ℕ → Ω → Fin d) (hmeas : ∀ n, Measurable (Z n))
    (hind : iIndepFun Z P) (hunif : ∀ n i, P (Z n ⁻¹' {i}) = (d : ℝ≥0∞)⁻¹) (m : ℕ) (i : Fin d) :
    (∀ k, P (Z k ⁻¹' {i}ᶜ) = 1 - (d : ℝ≥0∞)⁻¹) ∧
      P (exam2526CouponMiss Z m i) = (1 - (d : ℝ≥0∞)⁻¹) ^ m := by
  have hk : ∀ k, P (Z k ⁻¹' {i}ᶜ) = 1 - (d : ℝ≥0∞)⁻¹ := by
    intro k
    rw [Set.preimage_compl, prob_compl_eq_one_sub ((hmeas k) (measurableSet_singleton i)), hunif]
  refine ⟨hk, ?_⟩
  unfold exam2526CouponMiss
  rw [hind.measure_inter_preimage_eq_mul (Finset.range m) (sets := fun _ => {i}ᶜ)
    (fun _ _ => (measurableSet_singleton i).compl)]
  rw [Finset.prod_congr rfl (fun k _ => hk k)]
  simp

/-- The numerical inequality of line 568:
`d (1 - 1/d)^{⌈d log d + c d⌉} ≤ d exp(-(d log d + c d)/d) = e^{-c}`. -/
theorem exam2526_coupon_numeric (hd : 1 ≤ d) (c : ℝ) :
    (d : ℝ) * (1 - 1 / (d : ℝ)) ^ ⌈(d : ℝ) * Real.log d + c * d⌉₊ ≤
        (d : ℝ) * Real.exp (-(((d : ℝ) * Real.log d + c * d) / d)) ∧
      (d : ℝ) * Real.exp (-(((d : ℝ) * Real.log d + c * d) / d)) = Real.exp (-c) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  set M := ⌈(d : ℝ) * Real.log d + c * d⌉₊
  have h0 : 0 ≤ 1 - 1 / (d : ℝ) := by
    rw [sub_nonneg, div_le_one hdpos]; exact_mod_cast hd
  have hle1 : 1 - 1 / (d : ℝ) ≤ Real.exp (-(1 / d)) := by
    have := Real.add_one_le_exp (-(1 / (d : ℝ))); linarith
  have hpow : (1 - 1 / (d : ℝ)) ^ M ≤ Real.exp (-(M / d)) := by
    calc (1 - 1 / (d : ℝ)) ^ M ≤ Real.exp (-(1 / d)) ^ M := pow_le_pow_left₀ h0 hle1 M
      _ = Real.exp (-(M / d)) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hM : (d : ℝ) * Real.log d + c * d ≤ M := Nat.le_ceil _
  have hexp : Real.exp (-(M / d)) ≤ Real.exp (-(((d : ℝ) * Real.log d + c * d) / d)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact div_le_div_of_nonneg_right hM hdpos.le
  refine ⟨mul_le_mul_of_nonneg_left (hpow.trans hexp) hdpos.le, ?_⟩
  have : ((d : ℝ) * Real.log d + c * d) / d = Real.log d + c := by field_simp
  rw [this, neg_add, Real.exp_add, Real.exp_neg (Real.log d), Real.exp_log hdpos, ← mul_assoc,
    mul_inv_cancel₀ hdpos.ne', one_mul]

/-- Question 2(b) (lines 254–256) with the solution chain (lines 558–570):
for every `c > 0`, `P(T > ⌈d log d + c d⌉) ≤ e^{-c}`; more precisely
`P(T > m) = P(⋃ A_i) ≤ ∑ P(A_i) = d (1-1/d)^m ≤ e^{-c}` with `m = ⌈d log d + c d⌉`. -/
theorem source_exam2526_coupon_tail (hd : 1 ≤ d) (Z : ℕ → Ω → Fin d)
    (hmeas : ∀ n, Measurable (Z n)) (hind : iIndepFun Z P)
    (hunif : ∀ n i, P (Z n ⁻¹' {i}) = (d : ℝ≥0∞)⁻¹) (c : ℝ) (_hc : 0 < c) :
    let m := ⌈(d : ℝ) * Real.log d + c * d⌉₊
    P {ω | (m : ℕ∞) < exam2526CouponTime Z ω} = P (⋃ i, exam2526CouponMiss Z m i) ∧
      P (⋃ i, exam2526CouponMiss Z m i) ≤ ∑ i, P (exam2526CouponMiss Z m i) ∧
      ∑ i, P (exam2526CouponMiss Z m i) = ENNReal.ofReal ((d : ℝ) * (1 - 1 / (d : ℝ)) ^ m) ∧
      P {ω | (m : ℕ∞) < exam2526CouponTime Z ω} ≤ ENNReal.ofReal (Real.exp (-c)) := by
  intro m
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : P {ω | (m : ℕ∞) < exam2526CouponTime Z ω} = P (⋃ i, exam2526CouponMiss Z m i) := by
    rw [exam2526_coupon_tail_eq_union hd Z m]
  have h2 : P (⋃ i, exam2526CouponMiss Z m i) ≤ ∑ i, P (exam2526CouponMiss Z m i) :=
    measure_iUnion_fintype_le P _
  have hconv : (1 - (d : ℝ≥0∞)⁻¹) = ENNReal.ofReal (1 - 1 / (d : ℝ)) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, one_div,
      ENNReal.ofReal_inv_of_pos hdpos, ENNReal.ofReal_natCast]
  have h3 : ∑ i, P (exam2526CouponMiss Z m i) =
      ENNReal.ofReal ((d : ℝ) * (1 - 1 / (d : ℝ)) ^ m) := by
    simp_rw [(exam2526_coupon_miss_prob P Z hmeas hind hunif m _).2]
    have h0 : 0 ≤ 1 - 1 / (d : ℝ) := by
      rw [sub_nonneg, div_le_one hdpos]; exact_mod_cast hd
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hconv,
      ← ENNReal.ofReal_pow h0, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1]
  refine h2.trans (h3.le.trans (ENNReal.ofReal_le_ofReal ?_))
  have hn := exam2526_coupon_numeric hd c
  exact hn.1.trans hn.2.le

end ProSto.Markov
