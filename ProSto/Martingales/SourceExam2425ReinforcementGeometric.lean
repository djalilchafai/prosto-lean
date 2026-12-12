import ProSto.Martingales.SourceExam2425ReinforcementModel
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.IdentDistrib

/-! Problem « Renforcement », part 3 (geometric reinforcement, `r(x) = ρ x`,
`ρ > 1`), `examen-prosto-2024-2025.tex` lines 412–443, and its solution,
lines 778–832. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology unitInterval

noncomputable section

namespace ProSto.Martingales

/-- Geometric reinforcement `r(x) = ρ x`. -/
abbrev reinfGeo (ρ : ℝ) : ℝ → ℝ := fun x => ρ * x

theorem reinfGeo_measurable (ρ : ℝ) : Measurable (reinfGeo ρ) := measurable_const.mul measurable_id

/-- Question 3(a) (lines 414–415), solution lines 781–783 (induction):
`A_n = ρ^{S_n(α)}` and `B_n = ρ^{S_n(β)}`. -/
theorem source_exam2425_reinforcement_geometric_weights (ρ : ℝ) (x0 : Bool) (u : ℕ → I) (n : ℕ) :
    (reinfPath (reinfGeo ρ) x0 u n).2 =
      (ρ ^ reinfSα (reinfPath (reinfGeo ρ) x0 u) n, ρ ^ reinfSβ (reinfPath (reinfGeo ρ) x0 u) n) := by
  induction n with
  | zero => simp [reinfPath, reinfSα, reinfSβ]
  | succ n ih =>
    rw [reinfPath_succ_snd, ih, reinfSα_succ, reinfSβ_succ]
    cases h : (reinfPath (reinfGeo ρ) x0 u (n + 1)).1 <;> simp [pow_succ] <;> ring

/-- The probability of choosing `α` when the imbalance is `d`:
`1/(1+ρ^{-d})`. -/
def reinfQ (ρ : ℝ) (d : ℤ) : ℝ := 1 / (1 + ρ ^ (-d))

section Q

variable {ρ : ℝ} (hρ : 1 < ρ)
include hρ

theorem reinfQ_mem (d : ℤ) : reinfQ ρ d ∈ Icc (0 : ℝ) 1 := by
  have h : 0 < ρ ^ (-d) := zpow_pos (by linarith) _
  unfold reinfQ
  exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩

theorem reinfQ_pos (d : ℤ) : 0 < reinfQ ρ d := by
  have h : 0 < ρ ^ (-d) := zpow_pos (by linarith) _
  unfold reinfQ; positivity

theorem reinfQ_neg (d : ℤ) : reinfQ ρ (-d) = 1 - reinfQ ρ d := by
  have h0 : ρ ≠ 0 := by linarith
  have h : 0 < ρ ^ d := zpow_pos (by linarith) _
  unfold reinfQ
  rw [neg_neg, zpow_neg]
  field_simp
  ring

/-- For `ℓ ≥ 0`, `1/(1+ρ^{-ℓ}) = ρ^ℓ/(1+ρ^ℓ)`. -/
theorem reinfQ_natCast (ℓ : ℕ) : reinfQ ρ ℓ = ρ ^ ℓ / (1 + ρ ^ ℓ) := by
  have h : 0 < ρ ^ ℓ := pow_pos (by linarith) _
  unfold reinfQ
  rw [zpow_neg, zpow_natCast]
  field_simp
  ring

theorem reinfQ_mono {a b : ℤ} (hab : a ≤ b) : reinfQ ρ a ≤ reinfQ ρ b := by
  unfold reinfQ
  have ha : 0 < ρ ^ (-a) := zpow_pos (by linarith) _
  have hb : 0 < ρ ^ (-b) := zpow_pos (by linarith) _
  have : ρ ^ (-b) ≤ ρ ^ (-a) := zpow_le_zpow_right₀ hρ.le (by omega)
  apply one_div_le_one_div_of_le (by linarith); linarith

theorem reinfQ_inc_formula (d : ℤ) :
    (if 0 ≤ d then (1 : ℝ) else 0) * reinfQ ρ d + (if d ≤ 0 then (1 : ℝ) else 0) * (1 - reinfQ ρ d) =
      ρ ^ |d| / (1 + ρ ^ |d|) * (if d ≠ 0 then 1 else 0) + (if d = 0 then 1 else 0) := by
  rcases lt_trichotomy d 0 with h | h | h
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 0 < m ∧ d = -(m : ℤ) := ⟨(-d).toNat, by omega, by omega⟩
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      reinfQ_neg hρ, reinfQ_natCast hρ, abs_neg, Nat.abs_cast, zpow_natCast]
    ring
  · subst h; simp [reinfQ]
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 0 < m ∧ d = (m : ℤ) := ⟨d.toNat, by omega, by omega⟩
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      reinfQ_natCast hρ, Nat.abs_cast, zpow_natCast]
    ring

theorem reinfQ_dec_formula (d : ℤ) :
    (if d < 0 then (1 : ℝ) else 0) * reinfQ ρ d + (if 0 < d then (1 : ℝ) else 0) * (1 - reinfQ ρ d) =
      1 / (1 + ρ ^ |d|) * (if d ≠ 0 then 1 else 0) := by
  have hρ0 : 0 < ρ := by linarith
  rcases lt_trichotomy d 0 with h | h | h
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 0 < m ∧ d = -(m : ℤ) := ⟨(-d).toNat, by omega, by omega⟩
    rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      reinfQ_neg hρ, reinfQ_natCast hρ, abs_neg, Nat.abs_cast, zpow_natCast]
    have hp : 0 < ρ ^ m := pow_pos hρ0 _
    field_simp; ring
  · subst h; simp
  · obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, 0 < m ∧ d = (m : ℤ) := ⟨d.toNat, by omega, by omega⟩
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      reinfQ_natCast hρ, Nat.abs_cast, zpow_natCast]
    have hp : 0 < ρ ^ m := pow_pos hρ0 _
    field_simp; ring

end Q

theorem reinfQ_pow_ratio {ρ : ℝ} (hρ : 1 < ρ) (a b : ℕ) :
    ρ ^ a / (ρ ^ a + ρ ^ b) = reinfQ ρ ((a : ℤ) - b) := by
  have h0 : ρ ≠ 0 := by linarith
  have ha : 0 < ρ ^ a := pow_pos (by linarith) _
  have hb : 0 < ρ ^ b := pow_pos (by linarith) _
  unfold reinfQ
  rw [neg_sub, zpow_sub₀ h0, zpow_natCast, zpow_natCast]
  field_simp

theorem reinf_geometric_choice {ρ : ℝ} (hρ : 1 < ρ) (x0 : Bool) (u : ℕ → I) (n : ℕ) :
    (reinfPath (reinfGeo ρ) x0 u (n + 1)).1 =
      decide ((u (n + 1) : ℝ) ≤ reinfQ ρ (reinfΔ (reinfPath (reinfGeo ρ) x0 u) n)) := by
  rw [reinfPath_succ_fst, source_exam2425_reinforcement_geometric_weights]
  simp only []
  rw [reinfQ_pow_ratio hρ]
  rfl

theorem reinf_geometric_Δ_succ {ρ : ℝ} (hρ : 1 < ρ) (x0 : Bool) (u : ℕ → I) (n : ℕ) :
    reinfΔ (reinfPath (reinfGeo ρ) x0 u) (n + 1) = reinfΔ (reinfPath (reinfGeo ρ) x0 u) n +
      if (u (n + 1) : ℝ) ≤ reinfQ ρ (reinfΔ (reinfPath (reinfGeo ρ) x0 u) n) then 1 else -1 := by
  rw [reinfΔ_succ, reinf_geometric_choice hρ]
  by_cases h : (u (n + 1) : ℝ) ≤ reinfQ ρ (reinfΔ (reinfPath (reinfGeo ρ) x0 u) n) <;> simp [h]

theorem reinf_abs_step_inc (d : ℤ) (c : Prop) [Decidable c] :
    (if |d + (if c then 1 else -1)| = |d| + 1 then (1 : ℝ) else 0) =
      if c then (if 0 ≤ d then 1 else 0) else (if d ≤ 0 then 1 else 0) := by
  simp only [abs_eq_max_neg]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem reinf_abs_step_dec (d : ℤ) (c : Prop) [Decidable c] :
    (if |d + (if c then 1 else -1)| = |d| - 1 then (1 : ℝ) else 0) =
      if c then (if d < 0 then 1 else 0) else (if 0 < d then 1 else 0) := by
  simp only [abs_eq_max_neg]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem reinfΔ_natAbs_le (p : ℕ → Bool × ℝ × ℝ) (n : ℕ) : (reinfΔ p n).natAbs ≤ n := by
  have h := (reinfS_zero_and_sum p n).2.2
  unfold reinfΔ; omega

/-- Harmonicity of `f` for the imbalance away from zero, and the boundary
increment `f(1)-f(0)` at zero. -/
theorem reinfQ_harmonic {ρ : ℝ} (hρ : 1 < ρ) (f : ℕ → ℝ)
    (hrec : ∀ ℓ : ℕ, 1 ≤ ℓ → ρ ^ ℓ * (f (ℓ + 1) - f ℓ) = f ℓ - f (ℓ - 1)) (d : ℤ) :
    f (d + 1).natAbs * reinfQ ρ d + f (d - 1).natAbs * (1 - reinfQ ρ d) =
      f d.natAbs + (if d = 0 then f 1 - f 0 else 0) := by
  have hρ0 : 0 < ρ := by linarith
  rcases lt_trichotomy d 0 with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = -((m + 1 : ℕ) : ℤ) := ⟨(-d).toNat - 1, by omega⟩
    have e1 : (-((m + 1 : ℕ) : ℤ) + 1).natAbs = m := by omega
    have e2 : (-((m + 1 : ℕ) : ℤ) - 1).natAbs = m + 2 := by omega
    have e3 : (-((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
    rw [e1, e2, e3, ite_eq_right (by omega), reinfQ_neg hρ, reinfQ_natCast hρ]
    have hr := hrec (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hr
    have hp : 0 < ρ ^ (m + 1) := pow_pos hρ0 _
    field_simp
    linarith
  · subst h; simp [reinfQ]; ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = ((m + 1 : ℕ) : ℤ) := ⟨d.toNat - 1, by omega⟩
    have e1 : (((m + 1 : ℕ) : ℤ) + 1).natAbs = m + 2 := by omega
    have e2 : (((m + 1 : ℕ) : ℤ) - 1).natAbs = m := by omega
    have e3 : (((m + 1 : ℕ) : ℤ)).natAbs = m + 1 := by omega
    rw [e1, e2, e3, ite_eq_right (by omega), reinfQ_natCast hρ]
    have hr := hrec (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hr
    have hp : 0 < ρ ^ (m + 1) := pow_pos hρ0 _
    field_simp
    linarith

/-- A strictly increasing `g` with limit `L`, evaluated along a sequence of
naturals moving by `±1` at each step: if `g(a_n)` converges, its limit is `L`
and `a_n → ∞` (solution lines 795–801). -/
theorem reinf_discrete_limit (g : ℕ → ℝ) (hg : StrictMono g) (L : ℝ)
    (hL : Tendsto g atTop (𝓝 L)) (a : ℕ → ℕ) (ha : ∀ n, a (n + 1) = a n + 1 ∨ a n = a (n + 1) + 1)
    (l : ℝ) (hl : Tendsto (fun n => g (a n)) atTop (𝓝 l)) :
    l = L ∧ Tendsto a atTop atTop := by
  have hlt : ∀ k, g k < L := fun k =>
    lt_of_lt_of_le (hg (Nat.lt_succ_self k)) (hg.monotone.ge_of_tendsto hL (k + 1))
  have hlL : l ≤ L := le_of_tendsto' hl fun n => (hlt _).le
  have gaps : ∀ m : ℕ, ∃ δ > 0, ∀ j < m, δ ≤ g (j + 1) - g j := by
    intro m
    induction m with
    | zero => exact ⟨1, one_pos, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨δ, hδ, h⟩ := ih
      refine ⟨min δ (g (m + 1) - g m), lt_min hδ (sub_pos.mpr (hg (Nat.lt_succ_self m))),
        fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact (min_le_left _ _).trans (h j hj)
      · exact min_le_right _ _
  have hlL' : l = L := by
    refine le_antisymm hlL (not_lt.mp fun hlt' => ?_)
    obtain ⟨m, hm⟩ := (eventually_atTop.mp (hL.eventually (lt_mem_nhds hlt'))).imp
      fun m hm => hm m le_rfl
    obtain ⟨δ, hδ, hgap⟩ := gaps m
    set ε := min (g m - l) (δ / 2)
    have hε : 0 < ε := lt_min (sub_pos.mpr hm) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_atTop.mp hl ε hε |> fun ⟨N, h⟩ =>
      eventually_atTop.mpr ⟨N, h⟩)
    have hsmall (n : ℕ) (hn : N ≤ n) : a n < m := by
      by_contra hc
      have h1 := hN n hn
      rw [Real.dist_eq] at h1
      have h2 : g m ≤ g (a n) := hg.monotone (not_lt.mp hc)
      have h3 : ε ≤ g m - l := min_le_left _ _
      have := (abs_lt.mp h1).2
      linarith
    have h1 := hN N le_rfl
    have h2 := hN (N + 1) (Nat.le_succ N)
    rw [Real.dist_eq] at h1 h2
    have hε2 : ε ≤ δ / 2 := min_le_right _ _
    rcases ha N with h | h
    · have := hgap (a N) (by have := hsmall (N + 1) (Nat.le_succ N); omega)
      rw [← h] at this
      have := (abs_lt.mp h1).1; have := (abs_lt.mp h2).2
      linarith
    · have := hgap (a (N + 1)) (by have := hsmall N le_rfl; omega)
      rw [← h] at this
      have := (abs_lt.mp h1).2; have := (abs_lt.mp h2).1
      linarith
  refine ⟨hlL', tendsto_atTop.mpr fun K => ?_⟩
  rw [hlL'] at hl
  filter_upwards [hl.eventually (lt_mem_nhds (hlt K))] with n hn
  exact (hg.lt_iff_lt.mp hn).le

/-- The function of question 3(d): `f(0) = 0`, `f(n) = ∑_{k=0}^{n-1} ρ^{-k(k+1)/2}`. -/
def reinfF (ρ : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, ρ ^ (-((k : ℝ) * (k + 1) / 2))

section F

variable {ρ : ℝ} (hρ : 1 < ρ)
include hρ

theorem reinfF_term_pos (k : ℕ) : 0 < ρ ^ (-((k : ℝ) * (k + 1) / 2)) :=
  Real.rpow_pos_of_pos (by linarith) _

theorem reinfF_term_le (k : ℕ) : ρ ^ (-((k : ℝ) * (k + 1) / 2)) ≤ ρ⁻¹ ^ k := by
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hρ.le
  have : (k : ℝ) ≤ (k : ℝ) * (k + 1) / 2 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith
  linarith

theorem reinfF_summable : Summable (fun k : ℕ => ρ ^ (-((k : ℝ) * (k + 1) / 2))) :=
  Summable.of_nonneg_of_le (fun k => (reinfF_term_pos hρ k).le) (reinfF_term_le hρ)
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hρ))

theorem reinfF_strictMono : StrictMono (reinfF ρ) :=
  strictMono_nat_of_lt_succ fun n => by
    unfold reinfF; rw [Finset.sum_range_succ]; linarith [reinfF_term_pos hρ n]

theorem reinfF_tendsto :
    Tendsto (reinfF ρ) atTop (𝓝 (∑' k : ℕ, ρ ^ (-((k : ℝ) * (k + 1) / 2)))) :=
  (reinfF_summable hρ).hasSum.tendsto_sum_nat

theorem reinfF_nonneg (n : ℕ) : 0 ≤ reinfF ρ n :=
  Finset.sum_nonneg fun k _ => (reinfF_term_pos hρ k).le

theorem reinfF_le (n : ℕ) : reinfF ρ n ≤ ∑' k : ℕ, ρ ^ (-((k : ℝ) * (k + 1) / 2)) :=
  (reinfF_summable hρ).sum_le_tsum _ fun k _ => (reinfF_term_pos hρ k).le

theorem reinfF_zero_one : reinfF ρ 0 = 0 ∧ reinfF ρ 1 = 1 := by
  simp [reinfF]

/-- The function of 3(d) satisfies the hypotheses of 3(c). -/
theorem reinfF_rec (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ρ ^ ℓ * (reinfF ρ (ℓ + 1) - reinfF ρ ℓ) = reinfF ρ ℓ - reinfF ρ (ℓ - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  have hρ0 : 0 < ρ := by linarith
  have h1 : reinfF ρ (m + 1 + 1) - reinfF ρ (m + 1) = ρ ^ (-(((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) + 1) / 2)) := by
    simp only [reinfF, Finset.sum_range_succ (n := m + 1)]; ring
  have h2 : reinfF ρ (m + 1) - reinfF ρ (m + 1 - 1) = ρ ^ (-((m : ℝ) * (m + 1) / 2)) := by
    simp only [reinfF, Nat.add_sub_cancel, Finset.sum_range_succ (n := m)]; ring
  rw [h1, h2, ← Real.rpow_natCast, ← Real.rpow_add hρ0]
  congr 1
  push_cast
  ring

end F

/-- `p_d = ∏_{k=d}^∞ 1/(1+ρ^{-k})`, as the infimum (= limit) of the
decreasing partial products `∏_{k=d}^{d+m-1}`. -/
def reinfP (ρ : ℝ) (d : ℕ) : ℝ := ⨅ m : ℕ, ∏ k ∈ Finset.range m, reinfQ ρ ((d + k : ℕ) : ℤ)

section P

variable {ρ : ℝ} (hρ : 1 < ρ)
include hρ

theorem reinf_partial_mem (d m : ℕ) :
    ∏ k ∈ Finset.range m, reinfQ ρ ((d + k : ℕ) : ℤ) ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun k _ => (reinfQ_mem hρ _).1,
    Finset.prod_le_one₀ (fun k _ => (reinfQ_mem hρ _).1) fun k _ => (reinfQ_mem hρ _).2⟩

theorem reinf_partial_anti (d : ℕ) :
    Antitone (fun m => ∏ k ∈ Finset.range m, reinfQ ρ ((d + k : ℕ) : ℤ)) :=
  antitone_nat_of_succ_le fun m => by
    rw [Finset.prod_range_succ]
    exact mul_le_of_le_one_right (reinf_partial_mem hρ d m).1 (reinfQ_mem hρ _).2

/-- The infinite product is the limit of its partial products. -/
theorem reinfP_tendsto (d : ℕ) :
    Tendsto (fun m => ∏ k ∈ Finset.range m, reinfQ ρ ((d + k : ℕ) : ℤ)) atTop (𝓝 (reinfP ρ d)) :=
  tendsto_atTop_ciInf (reinf_partial_anti hρ d) ⟨0, fun _ ⟨m, hm⟩ => hm ▸ (reinf_partial_mem hρ d m).1⟩

theorem reinfP_le_partial (d m : ℕ) : reinfP ρ d ≤ ∏ k ∈ Finset.range m, reinfQ ρ ((d + k : ℕ) : ℤ) :=
  ciInf_le ⟨0, fun _ ⟨m, hm⟩ => hm ▸ (reinf_partial_mem hρ d m).1⟩ m

theorem reinfP_mem (d : ℕ) : reinfP ρ d ∈ Icc (0 : ℝ) 1 :=
  ⟨le_ciInf fun m => (reinf_partial_mem hρ d m).1, (reinfP_le_partial hρ d 0).trans (by simp)⟩

/-- `p_d = (1/(1+ρ^{-d})) p_{d+1}`. -/
theorem reinfP_succ (d : ℕ) : reinfP ρ d = reinfQ ρ (d : ℤ) * reinfP ρ (d + 1) := by
  have h1 := (reinfP_tendsto hρ d).comp (tendsto_add_atTop_nat 1)
  have h2 := (reinfP_tendsto hρ (d + 1)).const_mul (reinfQ ρ (d : ℤ))
  refine tendsto_nhds_unique h1 (h2.congr fun m => ?_)
  simp only [Function.comp_apply]
  rw [Finset.prod_range_succ']
  simp only [Nat.add_zero, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun k _ => by congr 2; omega

theorem reinfP_mono : Monotone (reinfP ρ) :=
  monotone_nat_of_le_succ fun d => by
    rw [reinfP_succ hρ d]
    exact mul_le_of_le_one_left (reinfP_mem hρ _).1 (reinfQ_mem hρ _).2

/-- Weierstrass product inequality. -/
theorem reinf_weierstrass (a : ℕ → ℝ) (ha : ∀ k, a k ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    1 - ∑ k ∈ Finset.range m, a k ≤ ∏ k ∈ Finset.range m, (1 - a k) := by
  clear hρ
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hp0 : 0 ≤ ∏ k ∈ Finset.range m, (1 - a k) :=
      Finset.prod_nonneg fun k _ => by linarith [(ha k).2]
    have hp1 : ∏ k ∈ Finset.range m, (1 - a k) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ => by linarith [(ha k).2]) fun k _ => by linarith [(ha k).1]
    nlinarith [(ha m).1, (ha m).2]

theorem reinfP_lower (d : ℕ) : 1 - ρ⁻¹ ^ d / (1 - ρ⁻¹) ≤ reinfP ρ d := by
  have hx0 : 0 ≤ ρ⁻¹ := by positivity
  have hx1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hρ0 : 0 < ρ := by linarith
  refine le_ciInf fun m => ?_
  have hcomp (k : ℕ) : 1 - reinfQ ρ ((d + k : ℕ) : ℤ) ≤ ρ⁻¹ ^ (d + k) := by
    rw [reinfQ_natCast hρ, inv_pow]
    have hp : 0 < ρ ^ (d + k) := pow_pos hρ0 _
    rw [show 1 - ρ ^ (d + k) / (1 + ρ ^ (d + k)) = 1 / (1 + ρ ^ (d + k)) by field_simp; ring]
    rw [div_le_iff₀ (by positivity)]
    rw [inv_mul_eq_div, le_div_iff₀ hp]; linarith
  have hw := reinf_weierstrass hρ (fun k => 1 - reinfQ ρ ((d + k : ℕ) : ℤ))
    (fun k => ⟨by linarith [(reinfQ_mem hρ ((d + k : ℕ) : ℤ)).2],
      by linarith [(reinfQ_mem hρ ((d + k : ℕ) : ℤ)).1]⟩) m
  simp only [sub_sub_cancel] at hw
  have hsum : ∑ k ∈ Finset.range m, (1 - reinfQ ρ ((d + k : ℕ) : ℤ)) ≤ ρ⁻¹ ^ d / (1 - ρ⁻¹) := by
    calc ∑ k ∈ Finset.range m, (1 - reinfQ ρ ((d + k : ℕ) : ℤ))
        ≤ ∑ k ∈ Finset.range m, ρ⁻¹ ^ d * ρ⁻¹ ^ k :=
          Finset.sum_le_sum fun k _ => by rw [← pow_add]; exact hcomp k
      _ = ρ⁻¹ ^ d * ∑ k ∈ Finset.range m, ρ⁻¹ ^ k := by rw [Finset.mul_sum]
      _ ≤ ρ⁻¹ ^ d * (1 / (1 - ρ⁻¹)) := by
          gcongr
          have := geom_sum_Ico_le_of_lt_one (m := 0) (n := m) hx0 hx1
          rw [Finset.range_eq_Ico]
          rw [pow_zero] at this
          exact this
      _ = ρ⁻¹ ^ d / (1 - ρ⁻¹) := by ring
  linarith

/-- `p_d → 1` as `d → ∞`. -/
theorem reinfP_tendsto_one : Tendsto (reinfP ρ) atTop (𝓝 1) := by
  have hx0 : 0 ≤ ρ⁻¹ := by positivity
  have hx1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hlow : Tendsto (fun d : ℕ => 1 - ρ⁻¹ ^ d / (1 - ρ⁻¹)) atTop (𝓝 1) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).div_const (1 - ρ⁻¹))
    simpa using tendsto_const_nhds.sub this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (reinfP_lower hρ)
    fun d => (reinfP_mem hρ d).2

theorem reinfP_pos (d : ℕ) : 0 < reinfP ρ d := by
  obtain ⟨D, hD⟩ := eventually_atTop.mp ((reinfP_tendsto_one hρ).eventually (lt_mem_nhds
    (show (0 : ℝ) < 1 by norm_num)))
  have key : ∀ k d, 0 < reinfP ρ (d + k) → 0 < reinfP ρ d := by
    intro k
    induction k with
    | zero => exact fun d h => h
    | succ k ih =>
      intro d h
      have h1 := ih (d + 1) (by rwa [show d + 1 + k = d + (k + 1) by omega])
      rw [reinfP_succ hρ d]; exact mul_pos (reinfQ_pos hρ _) h1
  exact key D d (hD (d + D) (by omega))

end P

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

section Conditional

variable (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ → Ω → I) (hU : ∀ n, Measurable (U n))
  (hind : iIndepFun (fun n => U (n + 1)) P) (hlaw : ∀ n, HasLaw (U (n + 1)) volume P)

include hU hind hlaw in
/-- Conditional expectation of a choice between two `ℱ_n`-measurable bounded
values according to `U_{n+1} ≤ Y`. -/
theorem reinf_condExp_ite (n : ℕ) (Y a b : Ω → ℝ) (hY : Measurable[reinfFiltration U hU n] Y)
    (h01 : ∀ ω, Y ω ∈ Icc (0 : ℝ) 1) (ha : Measurable[reinfFiltration U hU n] a)
    (hb : Measurable[reinfFiltration U hU n] b) (C : ℝ) (haC : ∀ ω, |a ω| ≤ C)
    (hbC : ∀ ω, |b ω| ≤ C) :
    P[fun ω => if (U (n + 1) ω : ℝ) ≤ Y ω then a ω else b ω | reinfFiltration U hU n]
      =ᵐ[P] fun ω => a ω * Y ω + b ω * (1 - Y ω) := by
  set ℱ := reinfFiltration U hU
  let ind : Ω → ℝ := fun ω => if (U (n + 1) ω : ℝ) ≤ Y ω then 1 else 0
  have hYm : Measurable Y := hY.mono (ℱ.le n) le_rfl
  have ham : Measurable a := ha.mono (ℱ.le n) le_rfl
  have hbm : Measurable b := hb.mono (ℱ.le n) le_rfl
  have hset : MeasurableSet {ω | (U (n + 1) ω : ℝ) ≤ Y ω} :=
    measurableSet_le (measurable_subtypeVal.comp (hU (n + 1))) hYm
  have hindm : Measurable ind := Measurable.ite hset measurable_const measurable_const
  have hind01 (ω : Ω) : |ind ω| ≤ 1 := by simp only [ind]; split_ifs <;> simp
  have hbint : Integrable b P := (integrable_const C).mono' hbm.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hbC ω)
  have hindint : Integrable ind P := (integrable_const (1 : ℝ)).mono' hindm.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hind01 ω)
  have hprodint : Integrable ((a - b) * ind) P :=
    (integrable_const (2 * C)).mono' ((ham.sub hbm).mul hindm).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, Pi.sub_apply]
        have h1 := abs_sub (a ω) (b ω)
        have h2 := hind01 ω
        have h3 : 0 ≤ |a ω - b ω| := abs_nonneg _
        nlinarith [haC ω, hbC ω])
  have hsplit : (fun ω => if (U (n + 1) ω : ℝ) ≤ Y ω then a ω else b ω) = b + (a - b) * ind := by
    funext ω; simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, ind]; split_ifs <;> ring
  have hK := reinf_condExp_indicator_le P U hU hind hlaw n Y hY h01
  rw [hsplit]
  refine (condExp_add hbint hprodint _).trans ?_
  rw [condExp_of_stronglyMeasurable (ℱ.le n) hb.stronglyMeasurable hbint]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (ha.sub hb).stronglyMeasurable hprodint
    hindint, hK] with ω h1 h2
  rw [Pi.add_apply, h1, Pi.mul_apply, h2]
  simp only [Pi.sub_apply]; ring

variable {ρ : ℝ} (hρ : 1 < ρ) (x0 : Bool)

omit [IsProbabilityMeasure P] in
include hU in
theorem reinf_geometric_Δ_adapted (n : ℕ) :
    Measurable[reinfFiltration U hU n] (fun ω => reinfΔ (reinfPath (reinfGeo ρ) x0 (fun k => U k ω)) n) := by
  unfold reinfΔ
  exact ((measurable_of_countable (fun m : ℕ => (m : ℤ))).comp
    (reinfSα_adapted (reinfGeo ρ) (reinfGeo_measurable ρ) x0 U hU n)).sub
    ((measurable_of_countable (fun m : ℕ => (m : ℤ))).comp
    (reinfSβ_adapted (reinfGeo ρ) (reinfGeo_measurable ρ) x0 U hU n))

omit [IsProbabilityMeasure P] in
include hU in
theorem reinf_geometric_Δ_measurable (n : ℕ) :
    Measurable (fun ω => reinfΔ (reinfPath (reinfGeo ρ) x0 (fun k => U k ω)) n) :=
  (reinf_geometric_Δ_adapted U hU x0 n).mono ((reinfFiltration U hU).le n) le_rfl

/-- Shorthand for the imbalance of the geometric model. -/
local notation "Δ[" n ", " ω "]" => reinfΔ (reinfPath (reinfGeo ρ) x0 (fun k => U k ω)) n

include hU hind hlaw hρ in
/-- Question 3(b) (lines 416–426), solution lines 784–787 (corrected index):
`ℙ(|Δ_{n+1}| = |Δ_n|+1 | ℱ_n) = ρ^{|Δ_n|}/(1+ρ^{|Δ_n|}) 1_{Δ_n≠0} + 1_{Δ_n=0}` and
`ℙ(|Δ_{n+1}| = |Δ_n|-1 | ℱ_n) = 1/(1+ρ^{|Δ_n|}) 1_{Δ_n≠0}`. -/
theorem source_exam2425_reinforcement_geometric_conditional (n : ℕ) :
    P[fun ω => if |Δ[n + 1, ω]| = |Δ[n, ω]| + 1 then (1 : ℝ) else 0 | reinfFiltration U hU n]
      =ᵐ[P] (fun ω => ρ ^ |Δ[n, ω]| / (1 + ρ ^ |Δ[n, ω]|) * (if Δ[n, ω] ≠ 0 then 1 else 0) +
        (if Δ[n, ω] = 0 then 1 else 0)) ∧
    P[fun ω => if |Δ[n + 1, ω]| = |Δ[n, ω]| - 1 then (1 : ℝ) else 0 | reinfFiltration U hU n]
      =ᵐ[P] (fun ω => 1 / (1 + ρ ^ |Δ[n, ω]|) * (if Δ[n, ω] ≠ 0 then 1 else 0)) := by
  have hΔ := reinf_geometric_Δ_adapted (ρ := ρ) U hU x0 n
  have hY : Measurable[reinfFiltration U hU n] (fun ω => reinfQ ρ (Δ[n, ω])) :=
    (measurable_of_countable (reinfQ ρ)).comp hΔ
  have hfun (c : ℤ → ℝ) : Measurable[reinfFiltration U hU n] (fun ω => c (Δ[n, ω])) :=
    (measurable_of_countable c).comp hΔ
  have hρ0 : 0 < ρ := by linarith
  constructor
  · have hite : (fun ω => if |Δ[n + 1, ω]| = |Δ[n, ω]| + 1 then (1 : ℝ) else 0) =
        fun ω => if (U (n + 1) ω : ℝ) ≤ reinfQ ρ (Δ[n, ω]) then (if 0 ≤ Δ[n, ω] then 1 else 0)
          else (if Δ[n, ω] ≤ 0 then 1 else 0) := by
      funext ω
      rw [reinf_geometric_Δ_succ hρ, reinf_abs_step_inc]
    rw [hite]
    refine (reinf_condExp_ite P U hU hind hlaw n _ _ _ hY (fun ω => reinfQ_mem hρ _)
      (hfun fun d => if 0 ≤ d then 1 else 0) (hfun fun d => if d ≤ 0 then 1 else 0) 1
      (fun ω => by split_ifs <;> simp) (fun ω => by split_ifs <;> simp)).trans
      (ae_of_all _ fun ω => ?_)
    exact reinfQ_inc_formula hρ _
  · have hite : (fun ω => if |Δ[n + 1, ω]| = |Δ[n, ω]| - 1 then (1 : ℝ) else 0) =
        fun ω => if (U (n + 1) ω : ℝ) ≤ reinfQ ρ (Δ[n, ω]) then (if Δ[n, ω] < 0 then 1 else 0)
          else (if 0 < Δ[n, ω] then 1 else 0) := by
      funext ω
      rw [reinf_geometric_Δ_succ hρ, reinf_abs_step_dec]
    rw [hite]
    refine (reinf_condExp_ite P U hU hind hlaw n _ _ _ hY (fun ω => reinfQ_mem hρ _)
      (hfun fun d => if d < 0 then 1 else 0) (hfun fun d => if 0 < d then 1 else 0) 1
      (fun ω => by split_ifs <;> simp) (fun ω => by split_ifs <;> simp)).trans
      (ae_of_all _ fun ω => ?_)
    exact reinfQ_dec_formula hρ _

include hU hind hlaw hρ in
/-- Conditional step of `f(|Δ|)` (solution lines 788–791, corrected):
`𝔼(f(|Δ_{n+1}|) | ℱ_n) = f(|Δ_n|) + (f(1)-f(0)) 1_{Δ_n=0}`. -/
theorem source_exam2425_reinforcement_geometric_f_step (f : ℕ → ℝ)
    (hrec : ∀ ℓ : ℕ, 1 ≤ ℓ → ρ ^ ℓ * (f (ℓ + 1) - f ℓ) = f ℓ - f (ℓ - 1)) (n : ℕ) :
    P[fun ω => f Δ[n + 1, ω].natAbs | reinfFiltration U hU n]
      =ᵐ[P] fun ω => f Δ[n, ω].natAbs + (if Δ[n, ω] = 0 then f 1 - f 0 else 0) := by
  have hΔ := reinf_geometric_Δ_adapted (ρ := ρ) U hU x0 n
  have hfun (c : ℤ → ℝ) : Measurable[reinfFiltration U hU n] (fun ω => c Δ[n, ω]) :=
    (measurable_of_countable c).comp hΔ
  set C := ∑ k ∈ Finset.range (n + 2), |f k|
  have hC (j : ℕ) (hj : j ≤ n + 1) : |f j| ≤ C :=
    Finset.single_le_sum (f := fun k => |f k|) (fun k _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have hite : (fun ω => f Δ[n + 1, ω].natAbs) = fun ω =>
      if (U (n + 1) ω : ℝ) ≤ reinfQ ρ Δ[n, ω] then f (Δ[n, ω] + 1).natAbs
      else f (Δ[n, ω] - 1).natAbs := by
    funext ω; rw [reinf_geometric_Δ_succ hρ]; split_ifs <;> rfl
  rw [hite]
  refine (reinf_condExp_ite P U hU hind hlaw n _ _ _ ((measurable_of_countable (reinfQ ρ)).comp hΔ)
    (fun ω => reinfQ_mem hρ _) (hfun fun d => f (d + 1).natAbs) (hfun fun d => f (d - 1).natAbs) C
    (fun ω => hC _ (by have := reinfΔ_natAbs_le (reinfPath (reinfGeo ρ) x0 (fun k => U k ω)) n; omega))
    (fun ω => hC _ (by have := reinfΔ_natAbs_le (reinfPath (reinfGeo ρ) x0 (fun k => U k ω)) n; omega))).trans
    (ae_of_all _ fun ω => ?_)
  exact reinfQ_harmonic hρ f hrec _

include hU hind hlaw hρ in
/-- Question 3(c) (lines 427–430), solution lines 788–791: if `f(1) ≥ f(0)`
and `ρ^ℓ (f(ℓ+1)-f(ℓ)) = f(ℓ)-f(ℓ-1)` for `ℓ ≥ 1`, then `(f(|Δ_n|))_n` is a
submartingale. -/
theorem source_exam2425_reinforcement_geometric_submartingale (f : ℕ → ℝ) (hf : f 0 ≤ f 1)
    (hrec : ∀ ℓ : ℕ, 1 ≤ ℓ → ρ ^ ℓ * (f (ℓ + 1) - f ℓ) = f ℓ - f (ℓ - 1)) :
    Submartingale (fun n ω => f Δ[n, ω].natAbs) (reinfFiltration U hU) P := by
  have hadapt (n : ℕ) : Measurable[reinfFiltration U hU n] (fun ω => f Δ[n, ω].natAbs) :=
    (measurable_of_countable (fun d : ℤ => f d.natAbs)).comp (reinf_geometric_Δ_adapted U hU x0 n)
  have hint (n : ℕ) : Integrable (fun ω => f Δ[n, ω].natAbs) P := by
    refine (integrable_const (∑ k ∈ Finset.range (n + 1), |f k|)).mono'
      ((hadapt n).mono ((reinfFiltration U hU).le n) le_rfl).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun k => |f k|) (fun k _ => abs_nonneg _)
      (Finset.mem_range.mpr (by
        have := reinfΔ_natAbs_le (reinfPath (reinfGeo ρ) x0 (fun k => U k ω)) n; omega))
  refine submartingale_nat (fun n => (hadapt n).stronglyMeasurable) hint fun n => ?_
  filter_upwards [source_exam2425_reinforcement_geometric_f_step P U hU hind hlaw hρ x0 f hrec n]
    with ω h
  rw [h]
  split_ifs <;> linarith

include hU hind hlaw hρ in
/-- Solution lines 788–791 as printed (false): `𝔼(f(|Δ_{n+1}|)|ℱ_n) =
f(|Δ_n|) + 1_{Δ_n=0}` fails for the admissible `f ≡ 0` at `n = 0`. -/
theorem source_exam2425_reinforcement_geometric_f_step_literal_counterexample :
    (0 : ℝ) ≤ 0 ∧ (∀ ℓ : ℕ, 1 ≤ ℓ → ρ ^ ℓ * ((0 : ℝ) - 0) = 0 - 0) ∧
    ¬ (P[fun ω => (fun _ : ℕ => (0 : ℝ)) Δ[0 + 1, ω].natAbs | reinfFiltration U hU 0]
      =ᵐ[P] fun ω => (fun _ : ℕ => (0 : ℝ)) Δ[0, ω].natAbs + (if Δ[0, ω] = 0 then 1 else 0)) := by
  refine ⟨le_rfl, fun ℓ _ => by ring, fun h => ?_⟩
  simp only [condExp_const ((reinfFiltration U hU).le 0), reinfΔ_zero, ↓reduceIte, zero_add] at h
  have := h.exists
  obtain ⟨ω, hω⟩ := this
  norm_num at hω

include hU hind hlaw hρ in
/-- Question 3(d) (lines 431–434) and solution lines 792–794: for
`f(0)=0`, `f(n)=∑_{k=0}^{n-1} ρ^{-k(k+1)/2}`, `(f(|Δ_n|))_n` is a bounded
submartingale (with values in `[0, ∑_k ρ^{-k(k+1)/2}]`) which converges almost
surely and in mean (`L¹`). -/
theorem source_exam2425_reinforcement_geometric_f_convergence :
    let F := fun n ω => reinfF ρ Δ[n, ω].natAbs
    let Finf := (reinfFiltration U hU).limitProcess F P
    Submartingale F (reinfFiltration U hU) P ∧
      (∀ n ω, F n ω ∈ Icc (0 : ℝ) (∑' k : ℕ, ρ ^ (-((k : ℝ) * (k + 1) / 2)))) ∧
      StronglyMeasurable Finf ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (Finf ω))) ∧
      Tendsto (fun n => eLpNorm (F n - Finf) 1 P) atTop (𝓝 0) := by
  intro F Finf
  set L := ∑' k : ℕ, ρ ^ (-((k : ℝ) * (k + 1) / 2))
  have hsub := source_exam2425_reinforcement_geometric_submartingale P U hU hind hlaw hρ x0
    (reinfF ρ) (by rw [(reinfF_zero_one hρ).1, (reinfF_zero_one hρ).2]; norm_num) (reinfF_rec hρ)
  have hbd (n : ℕ) (ω : Ω) : F n ω ∈ Icc (0 : ℝ) L := ⟨reinfF_nonneg hρ _, reinfF_le hρ _⟩
  have hFm (n : ℕ) : Measurable (F n) :=
    (measurable_of_countable (fun d : ℤ => reinfF ρ d.natAbs)).comp
      (reinf_geometric_Δ_measurable U hU x0 n)
  have hnorm (n : ℕ) (ω : Ω) : ‖F n ω‖ ≤ L := by
    rw [Real.norm_of_nonneg (hbd n ω).1]; exact (hbd n ω).2
  have hL1 : ∀ n, eLpNorm (F n) 1 P ≤ ENNReal.ofReal L := fun n => by
    calc eLpNorm (F n) 1 P ≤ eLpNorm (fun _ => L) 1 P :=
          eLpNorm_mono_real (hFm n).aestronglyMeasurable fun ω => hnorm n ω
      _ ≤ ENNReal.ofReal L := by
          rw [eLpNorm_const _ one_ne_zero (NeZero.ne P)]
          have hL0 : 0 ≤ L := (reinfF_nonneg hρ 0).trans (reinfF_le hρ 0)
          simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hL0]
  have hconv := hsub.ae_tendsto_limitProcess
    ((iSup_le hL1).trans_lt ENNReal.ofReal_lt_top)
  have hFinf : StronglyMeasurable Finf :=
    (Filtration.stronglyMeasurable_limitProcess (𝓕 := reinfFiltration U hU)).mono
      (iSup_le fun n => (reinfFiltration U hU).le n)
  refine ⟨hsub, hbd, hFinf, hconv, ?_⟩
  have hmem : MemLp Finf 1 P := by
    refine MemLp.of_bound hFinf.aestronglyMeasurable L ?_
    filter_upwards [hconv] with ω hω
    have h := isClosed_Icc.mem_of_tendsto hω (Eventually.of_forall fun n => hbd n ω)
    rw [Real.norm_of_nonneg h.1]; exact h.2
  have hui : UnifIntegrable F 1 P := by
    refine (uniformIntegrable_of le_rfl ENNReal.one_ne_top
      (fun n => (hFm n).aestronglyMeasurable) fun ε hε => ⟨Real.toNNReal (L + 1), fun n => ?_⟩).1
    have : {ω | Real.toNNReal (L + 1) ≤ ‖F n ω‖₊}.indicator (F n) = 0 := by
      funext ω
      rw [Set.indicator_of_notMem]; · rfl
      intro h
      have h' := Real.toNNReal_le_iff_le_coe.mp h
      rw [coe_nnNorm] at h'
      linarith [hnorm n ω]
    rw [this, eLpNorm_zero]; exact bot_le
  exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun n => (hFm n).aestronglyMeasurable) hmem hui hconv

include hU hind hlaw hρ in
/-- Question 3(e) (lines 435–436) and solution lines 795–801: `f` is
injective, `|Δ|` is never constant from one step to the next, the
submartingale `f(|Δ_n|)` converges almost surely to the only accumulation
point `∑_{k≥0} ρ^{-k(k+1)/2}` of `f(ℕ)`, hence `|Δ_n| → ∞` almost surely. -/
theorem source_exam2425_reinforcement_geometric_divergence :
    Function.Injective (reinfF ρ) ∧
    (∀ n ω, Δ[n + 1, ω].natAbs ≠ Δ[n, ω].natAbs) ∧
    ∀ᵐ ω ∂P, Tendsto (fun n => reinfF ρ Δ[n, ω].natAbs) atTop
        (𝓝 (∑' k : ℕ, ρ ^ (-((k : ℝ) * (k + 1) / 2)))) ∧
      Tendsto (fun n => Δ[n, ω].natAbs) atTop atTop := by
  obtain ⟨-, -, -, hconv, -⟩ := source_exam2425_reinforcement_geometric_f_convergence P U hU hind hlaw hρ x0
  have hstep (n : ℕ) (ω : Ω) : Δ[n + 1, ω].natAbs = Δ[n, ω].natAbs + 1 ∨
      Δ[n, ω].natAbs = Δ[n + 1, ω].natAbs + 1 := by
    rw [reinf_geometric_Δ_succ hρ]; split_ifs <;> omega
  refine ⟨(reinfF_strictMono hρ).injective, fun n ω => by rcases hstep n ω with h | h <;> omega, ?_⟩
  filter_upwards [hconv] with ω hω
  obtain ⟨hl, ha⟩ := reinf_discrete_limit (reinfF ρ) (reinfF_strictMono hρ) _ (reinfF_tendsto hρ)
    (fun n => Δ[n, ω].natAbs) (fun n => hstep n ω) _ hω
  exact ⟨hl ▸ hω, ha⟩

omit [IsProbabilityMeasure P] in
include hρ in
/-- « `|Δ|` croissante à partir du rang `N` » is the same as
`|Δ_{n+1}| = |Δ_n| + 1` for all `n ≥ N` (each step changes `|Δ|` by `±1`). -/
theorem reinf_geometric_croissante_iff (N : ℕ) (ω : Ω) :
    (∀ n ≥ N, |Δ[n, ω]| ≤ |Δ[n + 1, ω]|) ↔ ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1 := by
  have hstep (n : ℕ) : |Δ[n + 1, ω]| = |Δ[n, ω]| + 1 ∨ |Δ[n + 1, ω]| = |Δ[n, ω]| - 1 := by
    rw [reinf_geometric_Δ_succ hρ]; simp only [abs_eq_max_neg]; split_ifs <;> omega
  refine ⟨fun h n hn => ?_, fun h n hn => by rw [h n hn]; omega⟩
  rcases hstep n with h' | h'
  · exact h'
  · have := h n hn; omega

omit [IsProbabilityMeasure P] hind hlaw in
include hU in
theorem reinf_geometric_inc_measurable (n : ℕ) :
    MeasurableSet[reinfFiltration U hU (n + 1)] {ω | |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} := by
  have h1 := reinf_geometric_Δ_adapted (ρ := ρ) U hU x0 (n + 1)
  have h0 := (reinf_geometric_Δ_adapted (ρ := ρ) U hU x0 n).mono
    ((reinfFiltration U hU).mono (Nat.le_succ n)) le_rfl
  exact measurableSet_eq_fun ((measurable_of_countable (fun d : ℤ => |d|)).comp h1)
    ((measurable_of_countable (fun d : ℤ => |d| + 1)).comp h0)

include hU hind hlaw hρ in
/-- One step of the run: for `B ∈ ℱ_n`, `ℙ(B ∩ {|Δ_{n+1}| = |Δ_n|+1})` is the
integral over `B` of the conditional probability of question 3(b). -/
theorem reinf_geometric_step_integral (n : ℕ) (B : Set Ω) (hB : MeasurableSet[reinfFiltration U hU n] B) :
    P.real (B ∩ {ω | |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}) =
      ∫ ω in B, (ρ ^ |Δ[n, ω]| / (1 + ρ ^ |Δ[n, ω]|) * (if Δ[n, ω] ≠ 0 then 1 else 0) +
        (if Δ[n, ω] = 0 then 1 else 0)) ∂P := by
  set ℱ := reinfFiltration U hU
  have hincF : MeasurableSet {ω | |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} :=
    ℱ.le (n + 1) _ (reinf_geometric_inc_measurable U hU x0 n)
  have hBm : MeasurableSet B := ℱ.le n _ hB
  have hg : (fun ω => if |Δ[n + 1, ω]| = |Δ[n, ω]| + 1 then (1 : ℝ) else 0) =
      {ω | |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}.indicator 1 := by
    funext ω; simp [Set.indicator_apply]
  have hgint : Integrable (fun ω => if |Δ[n + 1, ω]| = |Δ[n, ω]| + 1 then (1 : ℝ) else 0) P := by
    rw [hg]; exact (integrable_const 1).indicator hincF
  have h1 : P.real (B ∩ {ω | |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}) =
      ∫ ω in B, (if |Δ[n + 1, ω]| = |Δ[n, ω]| + 1 then (1 : ℝ) else 0) ∂P := by
    rw [hg, integral_indicator_one hincF, measureReal_restrict_apply hincF, Set.inter_comm]
  rw [h1, ← setIntegral_condExp (ℱ.le n) hgint hB]
  refine setIntegral_congr_ae hBm ?_
  filter_upwards [(source_exam2425_reinforcement_geometric_conditional P U hU hind hlaw hρ x0 n).1]
    with ω hω _
  exact hω

include hU hind hlaw hρ in
theorem reinf_geometric_step_bounds (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (B : Set Ω)
    (hB : MeasurableSet[reinfFiltration U hU n] B) :
    ((∀ ω ∈ B, Δ[n, ω].natAbs = ℓ) →
      P.real (B ∩ {ω | |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}) = P.real B * reinfQ ρ ℓ) ∧
    ((∀ ω ∈ B, ℓ ≤ Δ[n, ω].natAbs) →
      P.real B * reinfQ ρ ℓ ≤ P.real (B ∩ {ω | |Δ[n + 1, ω]| = |Δ[n, ω]| + 1})) := by
  have hBm : MeasurableSet B := (reinfFiltration U hU).le n _ hB
  have hphi (ω : Ω) (h : Δ[n, ω] ≠ 0) :
      ρ ^ |Δ[n, ω]| / (1 + ρ ^ |Δ[n, ω]|) * (if Δ[n, ω] ≠ 0 then 1 else 0) +
        (if Δ[n, ω] = 0 then 1 else 0) = reinfQ ρ (Δ[n, ω].natAbs : ℤ) := by
    rw [ite_eq_left h, ite_eq_right h, Int.abs_eq_natAbs, zpow_natCast, reinfQ_natCast hρ]; ring
  rw [reinf_geometric_step_integral P U hU hind hlaw hρ x0 n B hB]
  constructor
  · intro hBℓ
    rw [setIntegral_congr_fun hBm (g := fun _ => reinfQ ρ ℓ) (fun ω hω => by
      have h := hBℓ ω hω
      simp only []
      rw [hphi ω (by omega), h]), setIntegral_const, smul_eq_mul]
  · intro hBℓ
    have hmeas : Measurable (fun ω => ρ ^ |Δ[n, ω]| / (1 + ρ ^ |Δ[n, ω]|) *
        (if Δ[n, ω] ≠ 0 then (1 : ℝ) else 0) + (if Δ[n, ω] = 0 then 1 else 0)) :=
      (measurable_of_countable (fun d : ℤ => ρ ^ |d| / (1 + ρ ^ |d|) *
        (if d ≠ 0 then (1 : ℝ) else 0) + (if d = 0 then 1 else 0))).comp
        (reinf_geometric_Δ_measurable U hU x0 n)
    have hint : Integrable (fun ω => ρ ^ |Δ[n, ω]| / (1 + ρ ^ |Δ[n, ω]|) *
        (if Δ[n, ω] ≠ 0 then (1 : ℝ) else 0) + (if Δ[n, ω] = 0 then 1 else 0)) P := by
      refine (integrable_const (2 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      have hp : 0 < ρ ^ |Δ[n, ω]| := zpow_pos (by linarith) _
      have h1 : ρ ^ |Δ[n, ω]| / (1 + ρ ^ |Δ[n, ω]|) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> split_ifs <;> nlinarith [div_nonneg hp.le (show (0:ℝ) ≤ 1 + ρ ^ |Δ[n, ω]| by positivity)]
    rw [← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const (by finiteness)) hint.integrableOn hBm
      fun ω hω => ?_
    have h := hBℓ ω hω
    rw [hphi ω (by omega)]
    exact reinfQ_mono hρ (by exact_mod_cast h)

include hρ in
omit [IsProbabilityMeasure P] hind hlaw in
theorem reinf_geometric_step_zero (n : ℕ) (B : Set Ω) (hB0 : ∀ ω ∈ B, Δ[n, ω] = 0) :
    B ∩ {ω | |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} = B := by
  refine Set.inter_eq_left.mpr fun ω hω => ?_
  simp only [mem_ofPred_eq]
  rw [reinf_geometric_Δ_succ hρ, hB0 ω hω]
  split_ifs <;> simp

/-- The run event `B ∩ {|Δ_{N+j+1}| = |Δ_{N+j}|+1, ∀ j < m}`. -/
def reinfRun (ρ : ℝ) (x0 : Bool) (U : ℕ → Ω → I) (N : ℕ) (B : Set Ω) (m : ℕ) : Set Ω :=
  B ∩ {ω | ∀ j < m, |reinfΔ (reinfPath (reinfGeo ρ) x0 (fun k => U k ω)) (N + j + 1)| =
    |reinfΔ (reinfPath (reinfGeo ρ) x0 (fun k => U k ω)) (N + j)| + 1}

omit mΩ in
theorem reinfRun_succ (N : ℕ) (B : Set Ω) (m : ℕ) :
    reinfRun ρ x0 U N B (m + 1) = reinfRun ρ x0 U N B m ∩ {ω | |Δ[N + m + 1, ω]| = |Δ[N + m, ω]| + 1} := by
  ext ω
  simp only [reinfRun, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨hB, h⟩; exact ⟨⟨hB, fun j hj => h j (by omega)⟩, h m (by omega)⟩
  · rintro ⟨⟨hB, h⟩, hm⟩
    refine ⟨hB, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact h j hj
    · exact hm

omit [IsProbabilityMeasure P] hind hlaw in
include hU in
theorem reinfRun_measurable (N : ℕ) (B : Set Ω) (hB : MeasurableSet[reinfFiltration U hU N] B) (m : ℕ) :
    MeasurableSet[reinfFiltration U hU (N + m)] (reinfRun ρ x0 U N B m) := by
  induction m with
  | zero => simpa [reinfRun] using hB
  | succ m ih =>
    rw [reinfRun_succ, ← add_assoc]
    exact ((reinfFiltration U hU).mono (Nat.le_succ (N + m)) _ ih).inter
      (reinf_geometric_inc_measurable U hU x0 (N + m))

omit mΩ in
theorem reinfRun_natAbs (N : ℕ) (B : Set Ω) (m : ℕ) (ω : Ω) (hω : ω ∈ reinfRun ρ x0 U N B m) :
    Δ[N + m, ω].natAbs = Δ[N, ω].natAbs + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [reinfRun_succ] at hω
    have h1 := ih hω.1
    have h2 : |Δ[N + m + 1, ω]| = |Δ[N + m, ω]| + 1 := hω.2
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h2
    show Δ[N + m + 1, ω].natAbs = _
    omega

include hU hind hlaw hρ in
theorem reinfRun_bounds (N D : ℕ) (hD : 1 ≤ D) (B : Set Ω)
    (hB : MeasurableSet[reinfFiltration U hU N] B) (m : ℕ) :
    ((∀ ω ∈ B, Δ[N, ω].natAbs = D) → P.real (reinfRun ρ x0 U N B m) =
      P.real B * ∏ k ∈ Finset.range m, reinfQ ρ ((D + k : ℕ) : ℤ)) ∧
    ((∀ ω ∈ B, D ≤ Δ[N, ω].natAbs) →
      P.real B * ∏ k ∈ Finset.range m, reinfQ ρ ((D + k : ℕ) : ℤ) ≤ P.real (reinfRun ρ x0 U N B m)) := by
  induction m with
  | zero =>
    have : reinfRun ρ x0 U N B 0 = B := by ext ω; simp [reinfRun]
    simp [this]
  | succ m ih =>
    have hR := reinfRun_measurable (ρ := ρ) U hU x0 N B hB m
    have hstep := reinf_geometric_step_bounds P U hU hind hlaw hρ x0 (N + m) (D + m) (by omega)
      (reinfRun ρ x0 U N B m) hR
    rw [reinfRun_succ, Finset.prod_range_succ]
    constructor
    · intro hBD
      rw [hstep.1 (fun ω hω => by rw [reinfRun_natAbs (ρ := ρ) U x0 N B m ω hω, hBD ω hω.1]),
        (ih.1 hBD), mul_assoc]
    · intro hBD
      have h1 := hstep.2 (fun ω hω => by rw [reinfRun_natAbs (ρ := ρ) U x0 N B m ω hω]; have := hBD ω hω.1; omega)
      have h2 := ih.2 hBD
      have hq := (reinfQ_mem hρ ((D + m : ℕ) : ℤ)).1
      calc P.real B * ((∏ k ∈ Finset.range m, reinfQ ρ ((D + k : ℕ) : ℤ)) * reinfQ ρ ((D + m : ℕ) : ℤ))
          = (P.real B * ∏ k ∈ Finset.range m, reinfQ ρ ((D + k : ℕ) : ℤ)) * reinfQ ρ ((D + m : ℕ) : ℤ) := by
            ring
        _ ≤ P.real (reinfRun ρ x0 U N B m) * reinfQ ρ ((D + m : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_right h2 hq
        _ ≤ _ := h1

omit mΩ in
theorem reinfRun_iInter (N : ℕ) (B : Set Ω) :
    ⋂ m, reinfRun ρ x0 U N B m = B ∩ {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} := by
  ext ω
  simp only [mem_iInter, reinfRun, mem_inter_iff, mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨(h 0).1, fun n hn => ?_⟩
    have := (h (n - N + 1)).2 (n - N) (by omega)
    rwa [show N + (n - N) = n by omega] at this
  · rintro ⟨hB, h⟩ m
    exact ⟨hB, fun j _ => h (N + j) (by omega)⟩

include hU in
omit hind hlaw in
theorem reinfRun_tendsto (N : ℕ) (B : Set Ω) (hB : MeasurableSet[reinfFiltration U hU N] B) :
    Tendsto (fun m => P.real (reinfRun ρ x0 U N B m)) atTop
      (𝓝 (P.real (B ∩ {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}))) := by
  rw [← reinfRun_iInter]
  have hanti : Antitone (reinfRun ρ x0 U N B) :=
    antitone_nat_of_succ_le fun m => by rw [reinfRun_succ]; exact inter_subset_left
  have h := tendsto_measure_iInter_atTop (μ := P)
    (fun m => ((reinfFiltration U hU).le (N + m) _
      (reinfRun_measurable (ρ := ρ) U hU x0 N B hB m)).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

include hU hind hlaw hρ in
/-- Exact run probability: on `B ∈ ℱ_N` with `|Δ_N| = D ≥ 1`,
`ℙ(B ∩ {∀ n ≥ N, |Δ_{n+1}| = |Δ_n|+1}) = ℙ(B) p_D`. -/
theorem reinfRun_limit_eq (N D : ℕ) (hD : 1 ≤ D) (B : Set Ω)
    (hB : MeasurableSet[reinfFiltration U hU N] B) (hBD : ∀ ω ∈ B, Δ[N, ω].natAbs = D) :
    P.real (B ∩ {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}) = P.real B * reinfP ρ D :=
  tendsto_nhds_unique (reinfRun_tendsto P U hU x0 N B hB)
    (((reinfP_tendsto hρ D).const_mul (P.real B)).congr fun m =>
      ((reinfRun_bounds P U hU hind hlaw hρ x0 N D hD B hB m).1 hBD).symm)

include hU hind hlaw hρ in
theorem reinfRun_limit_ge (N D : ℕ) (hD : 1 ≤ D) (B : Set Ω)
    (hB : MeasurableSet[reinfFiltration U hU N] B) (hBD : ∀ ω ∈ B, D ≤ Δ[N, ω].natAbs) :
    P.real B * reinfP ρ D ≤ P.real (B ∩ {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}) :=
  ge_of_tendsto' (reinfRun_tendsto P U hU x0 N B hB) fun m =>
    le_trans (mul_le_mul_of_nonneg_left (reinfP_le_partial hρ D m) measureReal_nonneg)
      ((reinfRun_bounds P U hU hind hlaw hρ x0 N D hD B hB m).2 hBD)

omit [IsProbabilityMeasure P] hind hlaw in
include hU in
theorem reinf_geometric_natAbs_eq_measurable (N d : ℕ) :
    MeasurableSet[reinfFiltration U hU N] {ω | Δ[N, ω].natAbs = d} :=
  (measurable_of_countable (fun z : ℤ => z.natAbs)).comp (reinf_geometric_Δ_adapted (ρ := ρ) U hU x0 N)
    (measurableSet_singleton d)

omit [IsProbabilityMeasure P] hind hlaw in
include hU in
theorem reinf_geometric_natAbs_ge_measurable (N D : ℕ) :
    MeasurableSet[reinfFiltration U hU N] {ω | D ≤ Δ[N, ω].natAbs} :=
  (measurable_of_countable (fun z : ℤ => z.natAbs)).comp (reinf_geometric_Δ_adapted (ρ := ρ) U hU x0 N)
    measurableSet_Ici

omit [IsProbabilityMeasure P] hind hlaw in
include hU in
theorem reinf_geometric_run_event_measurable (N : ℕ) :
    MeasurableSet {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} := by
  have : {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} =
      ⋂ n, ⋂ (_ : N ≤ n), {ω | |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} := by ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
    (reinfFiltration U hU).le (n + 1) _ (reinf_geometric_inc_measurable U hU x0 n)

include hU hind hlaw hρ in
/-- Question 3(f) (lines 437–439) and solution lines 802–810 (for `d ≥ 1`):
for all `N` and `d ≥ 1`, `ℙ(∀ n ≥ N, |Δ_{n+1}| = |Δ_n|+1 | |Δ_N| = d) = p_d
= ∏_{k=d}^∞ 1/(1+ρ^{-k})` whenever `ℙ(|Δ_N| = d) > 0`; it does not depend on
`N`; `p_d` is nondecreasing and tends to `1`. « Croissante à partir du rang
`N` » is equivalent to the `+1` steps. -/
theorem source_exam2425_reinforcement_geometric_run_conditional :
    (∀ N d : ℕ, 1 ≤ d →
      P.real ({ω | Δ[N, ω].natAbs = d} ∩ {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}) =
        P.real {ω | Δ[N, ω].natAbs = d} * reinfP ρ d ∧
      (P {ω | Δ[N, ω].natAbs = d} ≠ 0 →
        P[{ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} | {ω | Δ[N, ω].natAbs = d}] =
          ENNReal.ofReal (reinfP ρ d))) ∧
    (∀ d : ℕ, Tendsto (fun m => ∏ k ∈ Finset.range m, reinfQ ρ ((d + k : ℕ) : ℤ)) atTop
      (𝓝 (reinfP ρ d))) ∧
    (∀ d k : ℕ, reinfQ ρ ((d + k : ℕ) : ℤ) = 1 / (1 + ρ ^ (-((d + k : ℕ) : ℤ)))) ∧
    Monotone (reinfP ρ) ∧ Tendsto (reinfP ρ) atTop (𝓝 1) ∧
    (∀ N ω, (∀ n ≥ N, |Δ[n, ω]| ≤ |Δ[n + 1, ω]|) ↔ ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1) := by
  refine ⟨fun N d hd => ?_, reinfP_tendsto hρ, fun d k => rfl, reinfP_mono hρ, reinfP_tendsto_one hρ,
    fun N ω => reinf_geometric_croissante_iff U hρ x0 N ω⟩
  have hB := reinf_geometric_natAbs_eq_measurable (ρ := ρ) U hU x0 N d
  have heq := reinfRun_limit_eq P U hU hind hlaw hρ x0 N d hd _ hB fun ω hω => hω
  refine ⟨heq, fun hpos => ?_⟩
  have hBm : MeasurableSet {ω | Δ[N, ω].natAbs = d} := (reinfFiltration U hU).le N _ hB
  rw [cond_apply hBm, ← ofReal_measureReal (μ := P)
      (s := {ω | Δ[N, ω].natAbs = d} ∩ {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}), heq,
    ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ← mul_assoc,
    ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_mul]

include hU hind hlaw hρ in
/-- `ℙ(|Δ_M| ≥ D) → 1` as `M → ∞` (from `|Δ_M| → ∞` a.s.). -/
theorem reinf_geometric_tail_prob (D : ℕ) :
    Tendsto (fun M => P.real {ω | D ≤ Δ[M, ω].natAbs}) atTop (𝓝 1) := by
  obtain ⟨-, -, hdiv⟩ := source_exam2425_reinforcement_geometric_divergence P U hU hind hlaw hρ x0
  let C : ℕ → Set Ω := fun M => ⋂ n ∈ Ici M, {ω | D ≤ Δ[n, ω].natAbs}
  have hCmono : Monotone C := fun a b hab => biInter_subset_biInter_left fun n hn => le_trans hab hn
  have hCm (M : ℕ) : MeasurableSet (C M) :=
    MeasurableSet.biInter (to_countable _) fun n _ =>
      (reinfFiltration U hU).le n _ (reinf_geometric_natAbs_ge_measurable (ρ := ρ) U hU x0 n D)
  have hU1 : P.real (⋃ M, C M) = 1 := by
    rw [measureReal_congr (t := univ) ?_, probReal_univ]
    filter_upwards [hdiv] with ω hω
    simp only [eq_iff_iff, iff_true, mem_univ]
    obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp hω.2 D)
    exact mem_iUnion.mpr ⟨M, mem_iInter₂.mpr fun n hn => hM n hn⟩
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top P (⋃ M, C M))).comp
    (tendsto_measure_iUnion_atTop (μ := P) hCmono)
  rw [show (P (⋃ M, C M)).toReal = 1 from hU1] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds (fun M => ?_)
    (fun M => measureReal_le_one)
  exact measureReal_mono (biInter_subset_of_mem (show M ∈ Ici M from mem_Ici.mpr le_rfl))

include hU hind hlaw hρ in
/-- Question 3(g) (lines 440–441) and solution lines 811–818, 827–828:
almost surely `|Δ|` is (strictly) increasing from some random rank on. -/
theorem source_exam2425_reinforcement_geometric_eventually_increasing :
    ∀ᵐ ω ∂P, ∃ N, (∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1) ∧ ∀ n ≥ N, |Δ[n, ω]| ≤ |Δ[n + 1, ω]| := by
  let E := ⋃ N, {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}
  have hEm : MeasurableSet E :=
    MeasurableSet.iUnion fun N => reinf_geometric_run_event_measurable (ρ := ρ) U hU x0 N
  have hlow (D : ℕ) (hD : 1 ≤ D) (M : ℕ) : P.real {ω | D ≤ Δ[M, ω].natAbs} * reinfP ρ D ≤ P.real E :=
    (reinfRun_limit_ge P U hU hind hlaw hρ x0 M D hD _
      (reinf_geometric_natAbs_ge_measurable (ρ := ρ) U hU x0 M D) fun ω hω => hω).trans
      (measureReal_mono (inter_subset_right.trans (subset_iUnion_of_subset M subset_rfl)))
  have hD (D : ℕ) (hD : 1 ≤ D) : reinfP ρ D ≤ P.real E := by
    have := ((reinf_geometric_tail_prob P U hU hind hlaw hρ x0 D).mul_const (reinfP ρ D))
    rw [one_mul] at this
    exact le_of_tendsto' this fun M => hlow D hD M
  have hE1 : 1 ≤ P.real E := by
    refine le_of_tendsto' ((reinfP_tendsto_one hρ).comp (tendsto_add_atTop_nat 1)) fun D => ?_
    exact hD (D + 1) (by omega)
  have hnull : P Eᶜ = 0 := by
    rw [← measureReal_eq_zero_iff, measureReal_compl hEm, probReal_univ]
    linarith [measureReal_le_one (μ := P) (s := E)]
  filter_upwards [show ∀ᵐ ω ∂P, ω ∈ E from ae_iff.mpr hnull] with ω hω
  obtain ⟨N, hN⟩ := mem_iUnion.mp hω
  exact ⟨N, hN, (reinf_geometric_croissante_iff U hρ x0 N ω).mpr hN⟩

omit [IsProbabilityMeasure P] in
include hρ in
/-- Once `|Δ|` increases at every step from rank `N`, the path `X` is
constant from rank `N+2` on. -/
theorem reinf_geometric_absorbed (ω : Ω) (N : ℕ)
    (h : ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1) :
    ∀ n ≥ N + 2, (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) n).1 =
      (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) (N + 2)).1 := by
  have hX (n : ℕ) : Δ[n + 1, ω] = Δ[n, ω] +
      if (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) (n + 1)).1 = true then 1 else -1 :=
    reinfΔ_succ _ n
  have hne : Δ[N + 1, ω] ≠ 0 := by
    have := h N le_rfl; intro h0; rw [h0] at this; simp only [abs_eq_max_neg] at this; omega
  -- the sign of `Δ` is frozen from rank `N+1`, and so is the choice
  have key : ∀ k, (0 < Δ[N + 1, ω] → 0 < Δ[N + 1 + k, ω] ∧
      (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) (N + 1 + k + 1)).1 = true) ∧
      (Δ[N + 1, ω] < 0 → Δ[N + 1 + k, ω] < 0 ∧
      (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) (N + 1 + k + 1)).1 = false) := by
    intro k
    induction k with
    | zero =>
      have hs := h (N + 1) (by omega)
      have hx := hX (N + 1)
      constructor
      · intro hp
        refine ⟨by simpa using hp, ?_⟩
        cases hb : (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) (N + 1 + 0 + 1)).1
        · exfalso; simp only [Nat.add_zero] at hb; rw [hb] at hx; rw [hx] at hs
          simp only [abs_eq_max_neg] at hs; simp at hs; omega
        · rfl
      · intro hn
        refine ⟨by simpa using hn, ?_⟩
        cases hb : (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) (N + 1 + 0 + 1)).1
        · rfl
        · exfalso; simp only [Nat.add_zero] at hb; rw [hb] at hx; rw [hx] at hs
          simp only [abs_eq_max_neg] at hs; simp at hs; omega
    | succ k ih =>
      have hs := h (N + 1 + (k + 1)) (by omega)
      have hx := hX (N + 1 + (k + 1))
      have hprev := hX (N + 1 + k)
      constructor
      · intro hp
        obtain ⟨h1, h2⟩ := ih.1 hp
        rw [h2] at hprev
        have hpos : 0 < Δ[N + 1 + (k + 1), ω] := by
          rw [show N + 1 + (k + 1) = N + 1 + k + 1 by omega, hprev]; simp; omega
        refine ⟨hpos, ?_⟩
        cases hb : (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) (N + 1 + (k + 1) + 1)).1
        · exfalso; rw [hb] at hx; rw [hx] at hs
          simp only [abs_eq_max_neg] at hs; simp at hs; omega
        · rfl
      · intro hn
        obtain ⟨h1, h2⟩ := ih.2 hn
        rw [h2] at hprev
        have hneg : Δ[N + 1 + (k + 1), ω] < 0 := by
          rw [show N + 1 + (k + 1) = N + 1 + k + 1 by omega, hprev]; simp; omega
        refine ⟨hneg, ?_⟩
        cases hb : (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) (N + 1 + (k + 1) + 1)).1
        · rfl
        · exfalso; rw [hb] at hx; rw [hx] at hs
          simp only [abs_eq_max_neg] at hs; simp at hs; omega
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = N + 1 + k + 1 := ⟨n - N - 2, by omega⟩
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [(key k).2 hneg |>.2, show N + 2 = N + 1 + 0 + 1 by omega, (key 0).2 hneg |>.2]
  · rw [(key k).1 hpos |>.2, show N + 2 = N + 1 + 0 + 1 by omega, (key 0).1 hpos |>.2]

include hU hind hlaw hρ in
theorem reinf_geometric_level_step (n : ℕ) (c : ℤ) :
    P.real ({ω | Δ[n, ω] = c} ∩ {ω | (U (n + 1) ω : ℝ) ≤ reinfQ ρ Δ[n, ω]}) =
      P.real {ω | Δ[n, ω] = c} * reinfQ ρ c ∧
    P.real ({ω | Δ[n, ω] = c} ∩ {ω | ¬ (U (n + 1) ω : ℝ) ≤ reinfQ ρ Δ[n, ω]}) =
      P.real {ω | Δ[n, ω] = c} * (1 - reinfQ ρ c) := by
  have hΔ := reinf_geometric_Δ_adapted (ρ := ρ) U hU x0 n
  have hAF : MeasurableSet[reinfFiltration U hU n] {ω | Δ[n, ω] = c} := hΔ (measurableSet_singleton c)
  have hA : MeasurableSet {ω | Δ[n, ω] = c} := (reinfFiltration U hU).le n _ hAF
  have hY : Measurable[reinfFiltration U hU n] (fun ω => reinfQ ρ Δ[n, ω]) :=
    (measurable_of_countable (reinfQ ρ)).comp hΔ
  have hB : MeasurableSet {ω | (U (n + 1) ω : ℝ) ≤ reinfQ ρ Δ[n, ω]} :=
    measurableSet_le (measurable_subtypeVal.comp (hU (n + 1)))
      (hY.mono ((reinfFiltration U hU).le n) le_rfl)
  have h1 : P.real ({ω | Δ[n, ω] = c} ∩ {ω | (U (n + 1) ω : ℝ) ≤ reinfQ ρ Δ[n, ω]}) =
      P.real {ω | Δ[n, ω] = c} * reinfQ ρ c := by
    have hm := reinf_measure_inter_le P U hU hind hlaw n _ hY (fun ω => reinfQ_mem hρ _) _ hAF
    have hcongr : ∫⁻ ω in {ω | Δ[n, ω] = c}, ENNReal.ofReal (reinfQ ρ Δ[n, ω]) ∂P =
        ∫⁻ ω in {ω | Δ[n, ω] = c}, ENNReal.ofReal (reinfQ ρ c) ∂P :=
      setLIntegral_congr_fun hA fun ω hω => by rw [show Δ[n, ω] = c from hω]
    rw [hcongr, setLIntegral_const] at hm
    rw [measureReal_def, hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (reinfQ_mem hρ c).1,
      measureReal_def, mul_comm]
  refine ⟨h1, ?_⟩
  have h2 : {ω | Δ[n, ω] = c} ∩ {ω | ¬ (U (n + 1) ω : ℝ) ≤ reinfQ ρ Δ[n, ω]} =
      {ω | Δ[n, ω] = c} \ {ω | (U (n + 1) ω : ℝ) ≤ reinfQ ρ Δ[n, ω]} := rfl
  have h3 := measureReal_inter_add_sdiff (μ := P) (s := {ω | Δ[n, ω] = c}) hB
  rw [h2]; rw [h1] at h3; linarith

include hU hind hlaw hρ in
/-- The law of `Δ_n` is symmetric. -/
theorem reinf_geometric_law_symm (n : ℕ) (j : ℤ) :
    P.real {ω | Δ[n, ω] = j} = P.real {ω | Δ[n, ω] = -j} := by
  induction n generalizing j with
  | zero =>
    simp only [reinfΔ_zero]
    by_cases h : j = 0
    · subst h; simp
    · rw [show {ω : Ω | (0 : ℤ) = j} = ∅ by ext; simp; omega,
        show {ω : Ω | (0 : ℤ) = -j} = ∅ by ext; simp; omega]
  | succ n ih =>
    set A := {ω | (U (n + 1) ω : ℝ) ≤ reinfQ ρ Δ[n, ω]}
    have hA : MeasurableSet A :=
      measurableSet_le (measurable_subtypeVal.comp (hU (n + 1)))
        ((measurable_of_countable (reinfQ ρ)).comp (reinf_geometric_Δ_measurable U hU x0 n))
    have hlev (c : ℤ) : MeasurableSet {ω | Δ[n, ω] = c} :=
      (reinf_geometric_Δ_measurable U hU x0 n) (measurableSet_singleton c)
    have hsplit (i : ℤ) : P.real {ω | Δ[n + 1, ω] = i} =
        P.real {ω | Δ[n, ω] = i - 1} * reinfQ ρ (i - 1) +
          P.real {ω | Δ[n, ω] = i + 1} * (1 - reinfQ ρ (i + 1)) := by
      have he : {ω | Δ[n + 1, ω] = i} = ({ω | Δ[n, ω] = i - 1} ∩ A) ∪ ({ω | Δ[n, ω] = i + 1} ∩ Aᶜ) := by
        ext ω
        simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff, A]
        rw [reinf_geometric_Δ_succ hρ]
        split_ifs with h
        · constructor
          · intro h'; left; exact ⟨by omega, h⟩
          · rintro (⟨h1, -⟩ | ⟨-, h2⟩); · omega
            · exact absurd h h2
        · constructor
          · intro h'; right; exact ⟨by omega, h⟩
          · rintro (⟨-, h1⟩ | ⟨h2, -⟩); · exact absurd h1 h
            · omega
      have hd : Disjoint ({ω | Δ[n, ω] = i - 1} ∩ A) ({ω | Δ[n, ω] = i + 1} ∩ Aᶜ) :=
        Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right
      rw [he, measureReal_union hd ((hlev _).inter hA.compl),
        (reinf_geometric_level_step P U hU hind hlaw hρ x0 n (i - 1)).1]
      rw [show {ω | Δ[n, ω] = i + 1} ∩ Aᶜ =
        {ω | Δ[n, ω] = i + 1} ∩ {ω | ¬ (U (n + 1) ω : ℝ) ≤ reinfQ ρ Δ[n, ω]} from rfl,
        (reinf_geometric_level_step P U hU hind hlaw hρ x0 n (i + 1)).2]
    rw [hsplit j, hsplit (-j), ih (j - 1), ih (j + 1)]
    rw [show -(j - 1) = -j + 1 by ring, show -(j + 1) = -j - 1 by ring,
      show -j - 1 = -(j + 1) by ring, show -j + 1 = -(j - 1) by ring,
      reinfQ_neg hρ (j + 1), reinfQ_neg hρ (j - 1)]
    rw [← ih (j - 1), ← ih (j + 1)]
    ring

include hU hind hlaw hρ in
/-- For every `n ≥ 1`, `X_n` is a symmetric Bernoulli variable. -/
theorem reinf_geometric_choice_half (n : ℕ) :
    P.real {ω | (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) (n + 1)).1 = true} = 1 / 2 ∧
    P.real {ω | (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) (n + 1)).1 = false} = 1 / 2 := by
  have hΔm := reinf_geometric_Δ_measurable (ρ := ρ) U hU x0 n
  have hY : Measurable[reinfFiltration U hU n] (fun ω => reinfQ ρ Δ[n, ω]) :=
    (measurable_of_countable (reinfQ ρ)).comp (reinf_geometric_Δ_adapted U hU x0 n)
  have hYm : Measurable (fun ω => reinfQ ρ Δ[n, ω]) := (measurable_of_countable (reinfQ ρ)).comp hΔm
  have hset : {ω | (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) (n + 1)).1 = true} =
      {ω | (U (n + 1) ω : ℝ) ≤ reinfQ ρ Δ[n, ω]} := by
    ext ω; simp only [mem_ofPred_eq]; rw [reinf_geometric_choice hρ]; simp
  have hB : MeasurableSet {ω | (U (n + 1) ω : ℝ) ≤ reinfQ ρ Δ[n, ω]} :=
    measurableSet_le (measurable_subtypeVal.comp (hU (n + 1))) hYm
  have hint : Integrable (fun ω => reinfQ ρ Δ[n, ω]) P :=
    (integrable_const (1 : ℝ)).mono' hYm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (reinfQ_mem hρ _).1]; exact (reinfQ_mem hρ _).2)
  have hmean : P.real {ω | (U (n + 1) ω : ℝ) ≤ reinfQ ρ Δ[n, ω]} = ∫ ω, reinfQ ρ Δ[n, ω] ∂P := by
    have hm := reinf_measure_inter_le P U hU hind hlaw n _ hY (fun ω => reinfQ_mem hρ _) univ
      MeasurableSet.univ
    rw [univ_inter, Measure.restrict_univ] at hm
    rw [measureReal_def, hm, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω => (reinfQ_mem hρ _).1) hYm.aestronglyMeasurable]
  -- symmetry of the law of `Δ_n`
  have hident : IdentDistrib (fun ω => Δ[n, ω]) (fun ω => -Δ[n, ω]) P P := by
    refine ⟨hΔm.aemeasurable, hΔm.neg.aemeasurable, ?_⟩
    refine Measure.ext_of_singleton fun j => ?_
    have hneg : Measurable (fun ω => -Δ[n, ω]) := hΔm.neg
    rw [Measure.map_apply hΔm (measurableSet_singleton j),
      Measure.map_apply hneg (measurableSet_singleton j)]
    have h := reinf_geometric_law_symm P U hU hind hlaw hρ x0 n j
    rw [← ofReal_measureReal, ← ofReal_measureReal]
    congr 1
    convert h using 2 <;> ext ω <;> simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq] <;>
      constructor <;> intro h <;> omega
  have hsymm : ∫ ω, reinfQ ρ Δ[n, ω] ∂P = ∫ ω, reinfQ ρ (-Δ[n, ω]) ∂P :=
    (hident.comp (measurable_of_countable (reinfQ ρ))).integral_eq
  simp only [reinfQ_neg hρ] at hsymm
  rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, one_smul] at hsymm
  have hhalf : ∫ ω, reinfQ ρ Δ[n, ω] ∂P = 1 / 2 := by linarith
  have htrue : P.real {ω | (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) (n + 1)).1 = true} = 1 / 2 := by
    rw [hset, hmean, hhalf]
  refine ⟨htrue, ?_⟩
  have hc : {ω | (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) (n + 1)).1 = false} =
      {ω | (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) (n + 1)).1 = true}ᶜ := by
    ext ω; simp
  rw [hc, measureReal_compl (by rw [hset]; exact hB), probReal_univ, htrue]; norm_num

open Classical in
include hU hind hlaw hρ in
/-- Question 3(h) (lines 442–443) and solution lines 829–832: almost surely
the sequence `X` is absorbed by `α` or by `β`; the limit `X_∞` has the
symmetric Bernoulli law, as does every `X_n`, `n ≥ 1`; hence `X_n → X_∞`
almost surely and in law. -/
theorem source_exam2425_reinforcement_geometric_fixation :
    let X := fun n ω => (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) n).1
    let Xinf := fun ω => decide (∃ N, ∀ n ≥ N, X n ω = true)
    (∀ᵐ ω ∂P, ∃ N, ∀ n ≥ N, X n ω = X N ω) ∧ Measurable Xinf ∧
      (∀ᵐ ω ∂P, ∀ᶠ n in atTop, X n ω = Xinf ω) ∧
      P.real {ω | Xinf ω = true} = 1 / 2 ∧ P.real {ω | Xinf ω = false} = 1 / 2 ∧
      (∀ n ≥ 1, P.real {ω | X n ω = true} = 1 / 2 ∧ P.real {ω | X n ω = false} = 1 / 2) ∧
      (∀ n ≥ 1, P.map (X n) = P.map Xinf) := by
  intro X Xinf
  have hXm (n : ℕ) : Measurable (X n) :=
    measurable_fst.comp (reinfPath_measurable (reinfGeo ρ) (reinfGeo_measurable ρ) x0 U hU n)
  have hlev (n : ℕ) (b : Bool) : MeasurableSet {ω | X n ω = b} := hXm n (measurableSet_singleton b)
  have habs : ∀ᵐ ω ∂P, ∃ N, ∀ n ≥ N, X n ω = X N ω := by
    filter_upwards [source_exam2425_reinforcement_geometric_eventually_increasing P U hU hind hlaw hρ x0]
      with ω hω
    obtain ⟨N, hN, -⟩ := hω
    exact ⟨N + 2, reinf_geometric_absorbed U hρ x0 ω N hN⟩
  have hhalf (n : ℕ) (hn : 1 ≤ n) (b : Bool) : P.real {ω | X n ω = b} = 1 / 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    cases b
    · exact (reinf_geometric_choice_half P U hU hind hlaw hρ x0 m).2
    · exact (reinf_geometric_choice_half P U hU hind hlaw hρ x0 m).1
  -- eventual events
  let E : Bool → Set Ω := fun b => ⋃ N, ⋂ n ∈ Ici N, {ω | X n ω = b}
  have hEm (b : Bool) : MeasurableSet (E b) :=
    MeasurableSet.iUnion fun N => MeasurableSet.biInter (to_countable _) fun n _ => hlev n b
  have hEle (b : Bool) : P.real (E b) ≤ 1 / 2 := by
    have hmono : Monotone (fun N => ⋂ n ∈ Ici N, {ω | X n ω = b}) :=
      fun a c hac => biInter_subset_biInter_left fun n hn => le_trans hac hn
    have hlim := (ENNReal.tendsto_toReal (measure_ne_top P (E b))).comp
      (tendsto_measure_iUnion_atTop (μ := P) hmono)
    refine le_of_tendsto' hlim fun N => ?_
    simp only [Function.comp_apply]
    rw [← measureReal_def, ← hhalf (N + 1) (by omega) b]
    exact measureReal_mono (biInter_subset_of_mem (show N + 1 ∈ Ici N from mem_Ici.mpr (by omega)))
  have hdisj : Disjoint (E true) (E false) := by
    refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    obtain ⟨N1, hN1⟩ := mem_iUnion.mp h1
    obtain ⟨N2, hN2⟩ := mem_iUnion.mp h2
    have a := mem_iInter₂.mp hN1 (max N1 N2) (mem_Ici.mpr (le_max_left _ _))
    have c := mem_iInter₂.mp hN2 (max N1 N2) (mem_Ici.mpr (le_max_right _ _))
    simp only [mem_ofPred_eq] at a c
    rw [a] at c; exact Bool.noConfusion c
  have hcover : ∀ᵐ ω ∂P, ω ∈ E true ∪ E false := by
    filter_upwards [habs] with ω ⟨N, hN⟩
    cases hb : X N ω
    · exact Or.inr (mem_iUnion.mpr ⟨N, mem_iInter₂.mpr fun n hn => by
        simp only [mem_ofPred_eq]; rw [hN n hn, hb]⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨N, mem_iInter₂.mpr fun n hn => by
        simp only [mem_ofPred_eq]; rw [hN n hn, hb]⟩)
  have hsum : P.real (E true) + P.real (E false) = 1 := by
    rw [← measureReal_union hdisj (hEm false), measureReal_congr (t := univ) ?_, probReal_univ]
    filter_upwards [hcover] with ω hω
    simp only [mem_univ, eq_iff_iff, iff_true]; exact hω
  have hEt : P.real (E true) = 1 / 2 := by linarith [hEle true, hEle false]
  have hXinf_set : {ω | Xinf ω = true} = E true := by
    ext ω
    simp only [mem_ofPred_eq, decide_eq_true_eq, Xinf, E, mem_iUnion, mem_iInter, mem_Ici]
  have hXinfm : Measurable Xinf := by
    refine measurable_to_countable' fun b => ?_
    cases b
    · have : Xinf ⁻¹' {false} = (E true)ᶜ := by
        ext ω; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, ← hXinf_set, mem_ofPred_eq]
        cases Xinf ω <;> simp
      rw [this]; exact (hEm true).compl
    · have : Xinf ⁻¹' {true} = E true := hXinf_set
      rw [this]; exact hEm true
  have hXinf_false : P.real {ω | Xinf ω = false} = 1 / 2 := by
    have : {ω | Xinf ω = false} = (E true)ᶜ := by
      ext ω; simp only [mem_compl_iff, ← hXinf_set, mem_ofPred_eq]; cases Xinf ω <;> simp
    rw [this, measureReal_compl (hEm true), probReal_univ, hEt]; norm_num
  have hXinf_true : P.real {ω | Xinf ω = true} = 1 / 2 := by rw [hXinf_set, hEt]
  refine ⟨habs, hXinfm, ?_, hXinf_true, hXinf_false, fun n hn => ⟨hhalf n hn true, hhalf n hn false⟩,
    fun n hn => ?_⟩
  · filter_upwards [habs] with ω ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    rw [hN n hn]
    cases hb : X N ω
    · have : ω ∉ E true := fun h => Set.disjoint_left.mp hdisj h
        (mem_iUnion.mpr ⟨N, mem_iInter₂.mpr fun m hm => by
          simp only [mem_ofPred_eq]; rw [hN m hm, hb]⟩)
      have : Xinf ω ≠ true := fun h => this (hXinf_set ▸ h)
      cases h : Xinf ω
      · rfl
      · exact absurd h this
    · have : ω ∈ E true := mem_iUnion.mpr ⟨N, mem_iInter₂.mpr fun m hm => by
        simp only [mem_ofPred_eq]; rw [hN m hm, hb]⟩
      have h' : ω ∈ {ω | Xinf ω = true} := by rw [hXinf_set]; exact this
      exact h'.symm
  · refine Measure.ext_of_singleton fun b => ?_
    rw [Measure.map_apply (hXm n) (measurableSet_singleton b),
      Measure.map_apply hXinfm (measurableSet_singleton b), ← ofReal_measureReal, ← ofReal_measureReal]
    congr 1
    cases b
    · exact (hhalf n hn false).trans hXinf_false.symm
    · exact (hhalf n hn true).trans hXinf_true.symm

include hU hind hlaw hρ in
/-- Solution lines 784–787 as printed (false): the display uses `U_n`
instead of `U_{n+1}`; with the source convention `U_0 = 0` (line 417) it
would force `Δ_1 = 1`, whereas `ℙ(Δ_1 = -1) = 1/2`. Corrected companion:
the same display with `U_{n+1}` holds identically. -/
theorem source_exam2425_reinforcement_geometric_solution_index (hU0 : ∀ ω, U 0 ω = 0) :
    ¬ (∀ n, ∀ᵐ ω ∂P, Δ[n + 1, ω] = Δ[n, ω] +
        (if (U n ω : ℝ) ≤ 1 / (1 + ρ ^ (-Δ[n, ω])) then 1 else 0) -
        (if (U n ω : ℝ) > 1 / (1 + ρ ^ (-Δ[n, ω])) then 1 else 0)) ∧
    ∀ n ω, Δ[n + 1, ω] = Δ[n, ω] +
        (if (U (n + 1) ω : ℝ) ≤ 1 / (1 + ρ ^ (-Δ[n, ω])) then 1 else 0) -
        (if (U (n + 1) ω : ℝ) > 1 / (1 + ρ ^ (-Δ[n, ω])) then 1 else 0) := by
  refine ⟨fun h => ?_, fun n ω => ?_⟩
  · have h0 := h 0
    have hhalf := (reinf_geometric_choice_half P U hU hind hlaw hρ x0 0).2
    have hnull : P.real {ω | (reinfPath (reinfGeo ρ) x0 (fun k => U k ω) (0 + 1)).1 = false} = 0 := by
      rw [measureReal_eq_zero_iff]
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp h0)
      simp only [mem_ofPred_eq] at hω ⊢
      intro heq
      have hd := reinfΔ_succ (reinfPath (reinfGeo ρ) x0 (fun k => U k ω)) 0
      rw [hω, reinfΔ_zero, hU0 ω] at *
      have hq : ((0 : I) : ℝ) ≤ 1 / (1 + ρ ^ (-(0 : ℤ))) := by
        simp only [Set.Icc.coe_zero]; positivity
      rw [ite_eq_left hq, ite_eq_right (not_lt.mpr hq)] at heq
      simp at hd heq
      omega
    rw [hnull] at hhalf; norm_num at hhalf
  · rw [reinf_geometric_Δ_succ hρ]
    unfold reinfQ
    by_cases h : (U (n + 1) ω : ℝ) ≤ 1 / (1 + ρ ^ (-Δ[n, ω]))
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (not_lt.mpr h)]; ring
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (lt_of_not_ge h)]; ring

include hU hind hlaw hρ in
/-- Solution lines 802–808 as printed (false at `d = 0`): from `|Δ_N| = 0`
the first step is outward with probability one, so the conditional
probability is `p_1`, not `∏_{k=0}^∞ 1/(1+ρ^{-k}) = p_1/2`; counterexample at
`N = d = 0`. Corrected companion: `ℙ(… | Δ_N = 0) = p_1` (and `= p_d` for `d ≥ 1`). -/
theorem source_exam2425_reinforcement_geometric_solution_zero_state :
    (∀ N : ℕ, P {ω | Δ[N, ω].natAbs = 0} ≠ 0 →
      P[{ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} | {ω | Δ[N, ω].natAbs = 0}] =
        ENNReal.ofReal (reinfP ρ 1)) ∧
    reinfP ρ 0 = reinfP ρ 1 / 2 ∧ 0 < reinfP ρ 1 ∧
    P[{ω | ∀ n ≥ 0, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} | {ω | Δ[0, ω].natAbs = 0}] ≠
      ENNReal.ofReal (reinfP ρ 0) := by
  have hcorr (N : ℕ) : P.real ({ω | Δ[N, ω].natAbs = 0} ∩ {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}) =
      P.real {ω | Δ[N, ω].natAbs = 0} * reinfP ρ 1 := by
    have hB := reinf_geometric_natAbs_eq_measurable (ρ := ρ) U hU x0 N 0
    have hB' : MeasurableSet[reinfFiltration U hU (N + 1)] {ω | Δ[N, ω].natAbs = 0} :=
      (reinfFiltration U hU).mono (Nat.le_succ N) _ hB
    have hset : {ω | Δ[N, ω].natAbs = 0} ∩ {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} =
        {ω | Δ[N, ω].natAbs = 0} ∩ {ω | ∀ n ≥ N + 1, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h0, h⟩; exact ⟨h0, fun n hn => h n (by omega)⟩
      · rintro ⟨h0, h⟩
        refine ⟨h0, fun n hn => ?_⟩
        by_cases hnN : n = N
        · rw [hnN]
          have := reinf_geometric_step_zero U hρ x0 N {ω | Δ[N, ω].natAbs = 0}
            (fun ω hω => Int.natAbs_eq_zero.mp hω)
          have hmem : ω ∈ {ω | Δ[N, ω].natAbs = 0} ∩ {ω | |Δ[N + 1, ω]| = |Δ[N, ω]| + 1} := by
            rw [this]; exact h0
          exact hmem.2
        · exact h n (by omega)
    rw [hset]
    refine reinfRun_limit_eq P U hU hind hlaw hρ x0 (N + 1) 1 le_rfl _ hB' fun ω hω => ?_
    have h0 : Δ[N, ω] = 0 := Int.natAbs_eq_zero.mp hω
    rw [reinf_geometric_Δ_succ hρ, h0]; split_ifs <;> rfl
  have hcond (N : ℕ) (hpos : P {ω | Δ[N, ω].natAbs = 0} ≠ 0) :
      P[{ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} | {ω | Δ[N, ω].natAbs = 0}] =
        ENNReal.ofReal (reinfP ρ 1) := by
    have hBm : MeasurableSet {ω | Δ[N, ω].natAbs = 0} :=
      (reinfFiltration U hU).le N _ (reinf_geometric_natAbs_eq_measurable (ρ := ρ) U hU x0 N 0)
    rw [cond_apply hBm, ← ofReal_measureReal (μ := P)
        (s := {ω | Δ[N, ω].natAbs = 0} ∩ {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}), hcorr N,
      ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ← mul_assoc,
      ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_mul]
  have hP0 : reinfP ρ 0 = reinfP ρ 1 / 2 := by
    rw [reinfP_succ hρ 0]; simp [reinfQ]; ring
  have hp1 := reinfP_pos hρ 1
  refine ⟨hcond, hP0, hp1, ?_⟩
  have hfull : P {ω | Δ[0, ω].natAbs = 0} ≠ 0 := by
    have : {ω | Δ[0, ω].natAbs = 0} = univ := by ext ω; simp [reinfΔ_zero]
    rw [this]; simp
  rw [hcond 0 hfull, hP0]
  intro h
  have := (ENNReal.ofReal_eq_ofReal_iff hp1.le (by positivity)).mp h
  linarith

omit [IsProbabilityMeasure P] hind hlaw in
theorem reinf_geometric_level_null (N d : ℕ) (hd : N < d) : {ω | Δ[N, ω].natAbs = d} = ∅ := by
  ext ω
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  have := reinfΔ_natAbs_le (reinfPath (reinfGeo ρ) x0 (fun k => U k ω)) N
  omega

include hU in
omit hind hlaw in
theorem reinf_geometric_level_sum (N D : ℕ) :
    ∑ d ∈ Finset.range (N + 1), (if D ≤ d then P.real {ω | Δ[N, ω].natAbs = d} else 0) =
      P.real {ω | D ≤ Δ[N, ω].natAbs} := by
  rw [← Finset.sum_filter]
  have he : {ω | D ≤ Δ[N, ω].natAbs} =
      ⋃ d ∈ (Finset.range (N + 1)).filter (fun d => D ≤ d), {ω | Δ[N, ω].natAbs = d} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop]
    have := reinfΔ_natAbs_le (reinfPath (reinfGeo ρ) x0 (fun k => U k ω)) N
    constructor
    · intro h; exact ⟨_, ⟨by omega, h⟩, rfl⟩
    · rintro ⟨d, ⟨-, hd⟩, rfl⟩; exact hd
  have hdisj : Set.PairwiseDisjoint (↑((Finset.range (N + 1)).filter (fun d => D ≤ d)))
      (fun d : ℕ => {ω | Δ[N, ω].natAbs = d}) :=
    fun i _ j _ hij => Set.disjoint_left.mpr fun ω (h1 : _ = i) (h2 : _ = j) =>
      hij (h1.symm.trans h2)
  rw [he, measureReal_biUnion_finset hdisj (fun d _ => (reinfFiltration U hU).le N _
      (reinf_geometric_natAbs_eq_measurable (ρ := ρ) U hU x0 N d))]

/-- The series `∑_{d ≥ 0} p_d ℙ(|Δ_N| = d)` of the solution (line 817), and
its tail `∑_{d ≥ D}` (line 824). -/
def reinfSolSum (P : Measure Ω) (ρ : ℝ) (x0 : Bool) (U : ℕ → Ω → I) (D N : ℕ) : ℝ :=
  ∑' d : ℕ, if D ≤ d then reinfP ρ d *
    P.real {ω | (reinfΔ (reinfPath (reinfGeo ρ) x0 (fun k => U k ω)) N).natAbs = d} else 0

include hU hρ in
omit hind hlaw in
theorem reinfSolSum_eq (D N : ℕ) :
    reinfSolSum P ρ x0 U D N = ∑ d ∈ Finset.range (N + 1),
      (if D ≤ d then reinfP ρ d * P.real {ω | Δ[N, ω].natAbs = d} else 0) := by
  unfold reinfSolSum
  refine tsum_eq_sum fun d hd => ?_
  have : N < d := by simpa using hd
  rw [reinf_geometric_level_null (ρ := ρ) U x0 N d this]; simp

include hU hρ in
omit hind hlaw in
theorem reinfSolSum_bounds (D N : ℕ) :
    reinfP ρ D * P.real {ω | D ≤ Δ[N, ω].natAbs} ≤ reinfSolSum P ρ x0 U D N ∧
    reinfSolSum P ρ x0 U D N ≤ reinfSolSum P ρ x0 U 0 N ∧ reinfSolSum P ρ x0 U 0 N ≤ 1 := by
  rw [reinfSolSum_eq P U hU hρ x0, reinfSolSum_eq P U hU hρ x0]
  refine ⟨?_, ?_, ?_⟩
  · rw [← reinf_geometric_level_sum P U hU x0 N D, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    split_ifs with h
    · exact mul_le_mul_of_nonneg_right (reinfP_mono hρ h) measureReal_nonneg
    · simp
  · refine Finset.sum_le_sum fun d _ => ?_
    have := mul_nonneg (reinfP_mem hρ d).1 (measureReal_nonneg (μ := P)
      (s := {ω | Δ[N, ω].natAbs = d}))
    split_ifs <;> simp_all
  · calc ∑ d ∈ Finset.range (N + 1), (if 0 ≤ d then reinfP ρ d * P.real {ω | Δ[N, ω].natAbs = d} else 0)
        ≤ ∑ d ∈ Finset.range (N + 1), (if 0 ≤ d then P.real {ω | Δ[N, ω].natAbs = d} else 0) :=
          Finset.sum_le_sum fun d _ => by
            simp only [zero_le, ↓reduceIte]
            exact mul_le_of_le_one_left measureReal_nonneg (reinfP_mem hρ d).2
      _ = P.real {ω | 0 ≤ Δ[N, ω].natAbs} := reinf_geometric_level_sum P U hU x0 N 0
      _ ≤ 1 := measureReal_le_one

include hU hind hlaw hρ in
/-- Solution lines 811–818: `ℙ(∃ N, ∀ n ≥ N, |Δ_{n+1}| = |Δ_n|+1) ≥
sup_N ℙ(∀ n ≥ N, …)`, and `sup_N ℙ(∀ n ≥ N, …) = sup_N ∑_{d≥0} p_d ℙ(|Δ_N| = d)`
(both suprema equal `1`; `p_d = ∏_{k=d}^∞ 1/(1+ρ^{-k})` as printed, including
`d = 0`). -/
theorem source_exam2425_reinforcement_geometric_solution_sup :
    (∀ N, P.real {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1} ≤
      P.real {ω | ∃ N, ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}) ∧
    (⨆ N, P.real {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}) = ⨆ N, reinfSolSum P ρ x0 U 0 N ∧
    (⨆ N, reinfSolSum P ρ x0 U 0 N) = 1 := by
  have hbddE : BddAbove (range fun N => P.real {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}) :=
    ⟨1, fun _ ⟨N, hN⟩ => hN ▸ measureReal_le_one⟩
  have hbddS : BddAbove (range fun N => reinfSolSum P ρ x0 U 0 N) :=
    ⟨1, fun _ ⟨N, hN⟩ => hN ▸ (reinfSolSum_bounds P U hU hρ x0 0 N).2.2⟩
  have hsup_ge (a : ℕ → ℝ) (ha : BddAbove (range a))
      (hlow : ∀ D, 1 ≤ D → ∀ N, reinfP ρ D * P.real {ω | D ≤ Δ[N, ω].natAbs} ≤ a N) :
      1 ≤ ⨆ N, a N := by
    have hD (D : ℕ) (hD : 1 ≤ D) : reinfP ρ D ≤ ⨆ N, a N := by
      have := (reinf_geometric_tail_prob P U hU hind hlaw hρ x0 D).const_mul (reinfP ρ D)
      rw [mul_one] at this
      exact le_of_tendsto' this fun N => (hlow D hD N).trans (le_ciSup ha N)
    exact le_of_tendsto' ((reinfP_tendsto_one hρ).comp (tendsto_add_atTop_nat 1))
      fun D => hD (D + 1) (by omega)
  have hE1 : (⨆ N, P.real {ω | ∀ n ≥ N, |Δ[n + 1, ω]| = |Δ[n, ω]| + 1}) = 1 := by
    refine le_antisymm (ciSup_le fun N => measureReal_le_one) (hsup_ge _ hbddE fun D hD N => ?_)
    rw [mul_comm]
    exact (reinfRun_limit_ge P U hU hind hlaw hρ x0 N D hD _
      (reinf_geometric_natAbs_ge_measurable (ρ := ρ) U hU x0 N D) fun ω hω => hω).trans
      (measureReal_mono inter_subset_right)
  have hS1 : (⨆ N, reinfSolSum P ρ x0 U 0 N) = 1 := by
    refine le_antisymm (ciSup_le fun N => (reinfSolSum_bounds P U hU hρ x0 0 N).2.2)
      (hsup_ge _ hbddS fun D _ N => ?_)
    have h := reinfSolSum_bounds P U hU hρ x0 D N
    exact h.1.trans h.2.1
  refine ⟨fun N => measureReal_mono fun ω hω => ⟨N, hω⟩, by rw [hE1, hS1], hS1⟩

include hU hind hlaw hρ in
/-- Solution lines 819–820: for every `d`, `ℙ(|Δ_N| = d) → 0` as `N → ∞`. -/
theorem source_exam2425_reinforcement_geometric_solution_level_vanish (d : ℕ) :
    Tendsto (fun N => P.real {ω | Δ[N, ω].natAbs = d}) atTop (𝓝 0) := by
  have h := reinf_geometric_tail_prob P U hU hind hlaw hρ x0 (d + 1)
  have hup : Tendsto (fun N => 1 - P.real {ω | d + 1 ≤ Δ[N, ω].natAbs}) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun N => measureReal_nonneg) fun N => ?_
  have hm := (reinfFiltration U hU).le N _ (reinf_geometric_natAbs_ge_measurable (ρ := ρ) U hU x0 N (d + 1))
  rw [← probReal_univ (μ := P), ← measureReal_compl hm]
  exact measureReal_mono fun ω hω => by
    simp only [mem_ofPred_eq] at hω; simp only [mem_compl_iff, mem_ofPred_eq]; omega

include hU hind hlaw hρ in
/-- Solution lines 821–826: for every `D`,
`sup_N ∑_{d≥0} p_d ℙ(|Δ_N|=d) ≥ sup_N ∑_{d≥D} p_d ℙ(|Δ_N|=d) ≥ p_D`. -/
theorem source_exam2425_reinforcement_geometric_solution_tail_bound (D : ℕ) :
    (⨆ N, reinfSolSum P ρ x0 U D N) ≤ ⨆ N, reinfSolSum P ρ x0 U 0 N ∧
    reinfP ρ D ≤ ⨆ N, reinfSolSum P ρ x0 U D N := by
  have hbdd (D' : ℕ) : BddAbove (range fun N => reinfSolSum P ρ x0 U D' N) :=
    ⟨1, fun _ ⟨N, hN⟩ => hN ▸ ((reinfSolSum_bounds P U hU hρ x0 D' N).2.1.trans
      (reinfSolSum_bounds P U hU hρ x0 D' N).2.2)⟩
  refine ⟨ciSup_le fun N => ((reinfSolSum_bounds P U hU hρ x0 D N).2.1).trans (le_ciSup (hbdd 0) N), ?_⟩
  have := (reinf_geometric_tail_prob P U hU hind hlaw hρ x0 D).const_mul (reinfP ρ D)
  rw [mul_one] at this
  exact le_of_tendsto' this fun N => (reinfSolSum_bounds P U hU hρ x0 D N).1.trans (le_ciSup (hbdd D) N)

end Conditional

end ProSto.Martingales
