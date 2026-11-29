import ProSto.Martingales.L2BoundedSourceTheorem
import ProSto.Martingales.SourceMartingaleCltIndependentSums
import ProSto.Martingales.TransformAdapted
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic


/-!
# Partiel 2024–2025, exercise 3: strong law for square-integrable martingales

Source: `partiel-prosto-2024-2025.tex`, exercise "Loi forte des grands nombres
pour les martingales de carré intégrable" (lines 174–210) and its solution
(lines 463–518).

Standing model: an arbitrary probability space, an arbitrary filtration `ℱ`, a
real martingale `M` with `M n ∈ L²` for all `n`, and its actual predictable
bracket `obliqueBracket ℱ μ M` (accepted module `DoobDecompositionBracket`),
whose value at `n` is `∑_{k<n} E((M_{k+1}-M_k)² | ℱ_k)`, i.e. the source
`∑_{k=1}^n E((ΔM)_k² | ℱ_{k-1})`. `⟨M⟩_∞` is `obliqueBracketInfinity`, the
`ℝ≥0∞` supremum (= a.s. increasing limit). Lean index `k` of an increment is the
source index `k+1`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace ProSto.Martingales

/-- Weighted Cesàro step used in Kronecker's lemma. -/
theorem partiel2425_weighted_cesaro (d w T : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k)
    (hdw : ∀ n, ∑ k ∈ range n, d k ≤ w n) (hw : ∀ n, 0 < w n)
    (hwtop : Tendsto w atTop atTop) (hT : Tendsto T atTop (𝓝 0)) :
    Tendsto (fun n => (∑ k ∈ range n, d k * T k) / w n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hT (ε / 2) (by positivity)
  set K : ℝ := ∑ k ∈ range N0, d k * |T k| with hK
  have hK0 : 0 ≤ K := sum_nonneg fun k _ => mul_nonneg (hd k) (abs_nonneg _)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (hwtop.eventually_ge_atTop (2 * K / ε + 1))
  refine ⟨max N0 N1, fun n hn => ?_⟩
  have hn0 : N0 ≤ n := le_of_max_le_left hn
  have hn1 : N1 ≤ n := le_of_max_le_right hn
  have hwn := hw n
  have hwbig : 2 * K / ε + 1 ≤ w n := hN1 n hn1
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hwn, div_lt_iff₀ hwn]
  have hsplit : ∑ k ∈ range n, d k * |T k| =
      K + ∑ k ∈ Ico N0 n, d k * |T k| := by
    rw [hK, sum_range_add_sum_Ico _ hn0]
  have htail : ∑ k ∈ Ico N0 n, d k * |T k| ≤ ε / 2 * ∑ k ∈ range n, d k := by
    calc ∑ k ∈ Ico N0 n, d k * |T k| ≤ ∑ k ∈ Ico N0 n, d k * (ε / 2) := by
          refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hd k)
          have := hN0 k (mem_Ico.1 hk).1
          rw [Real.dist_eq, sub_zero] at this
          exact this.le
      _ = ε / 2 * ∑ k ∈ Ico N0 n, d k := by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      _ ≤ ε / 2 * ∑ k ∈ range n, d k := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← sum_range_add_sum_Ico _ hn0]
          have : 0 ≤ ∑ k ∈ range N0, d k := sum_nonneg fun k _ => hd k
          linarith
  have habs : |∑ k ∈ range n, d k * T k| ≤ ∑ k ∈ range n, d k * |T k| := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (hd k)]
  have hKlt : K < ε / 2 * w n := by
    have h1 : 2 * K / ε < w n := by linarith
    rw [div_lt_iff₀ hε] at h1
    linarith
  have := hdw n
  nlinarith

/-- Kronecker's lemma, zero-indexed core form. -/
theorem partiel2425_kronecker_core (u w : ℕ → ℝ) (s : ℝ)
    (hu : Tendsto (fun n => ∑ k ∈ range n, u k) atTop (𝓝 s))
    (hw : ∀ n, 0 < w n) (hmono : Monotone w) (hwtop : Tendsto w atTop atTop) :
    Tendsto (fun n => (∑ k ∈ range (n + 1), w k * u k) / w n) atTop (𝓝 0) := by
  set S : ℕ → ℝ := fun n => ∑ k ∈ range n, u k with hS
  set T : ℕ → ℝ := fun k => S (k + 1) - s with hTdef
  set d : ℕ → ℝ := fun k => w (k + 1) - w k with hd
  have hd0 : ∀ k, 0 ≤ d k := fun k => sub_nonneg.2 (hmono (Nat.le_succ k))
  have hdsum : ∀ n, ∑ k ∈ range n, d k = w n - w 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; simp only [hd]; ring
  have habel : ∀ n, ∑ k ∈ range (n + 1), w k * u k =
      w n * S (n + 1) - ∑ k ∈ range n, d k * S (k + 1) := by
    intro n; induction n with
    | zero => simp [hS]
    | succ n ih =>
        rw [sum_range_succ, ih, sum_range_succ (fun k => d k * S (k + 1))]
        simp only [hS, hd, sum_range_succ]
        ring
  have hform : ∀ n, (∑ k ∈ range (n + 1), w k * u k) / w n =
      T n - (∑ k ∈ range n, d k * T k) / w n + w 0 * s / w n := by
    intro n
    have hwn := (hw n).ne'
    have hsplit : ∑ k ∈ range n, d k * S (k + 1) =
        ∑ k ∈ range n, d k * T k + (w n - w 0) * s := by
      rw [← hdsum n, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by simp only [hTdef]; ring
    rw [habel n, hsplit]
    field_simp
    ring
  simp_rw [hform]
  have hT : Tendsto T atTop (𝓝 0) := by
    have := (hu.comp (tendsto_add_atTop_nat 1)).sub_const s
    simpa [hTdef, sub_self] using this
  have hC := partiel2425_weighted_cesaro d w T hd0
    (fun n => by rw [hdsum n]; linarith [hw 0]) hw hwtop hT
  have h3 : Tendsto (fun n => w 0 * s / w n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hwtop).const_mul (w 0 * s)
  simpa using (hT.sub hC).add h3

/-- Kronecker's lemma in the source indexing: if `∑_{n≥1} u_n` converges and
`0 < w_n ↗ ∞` (for `n ≥ 1`), then `(1/w_n) ∑_{k=1}^n w_k u_k → 0`. -/
theorem source_partiel2425_kronecker (u w : ℕ → ℝ)
    (hu : ∃ s, Tendsto (fun n => ∑ k ∈ Icc 1 n, u k) atTop (𝓝 s))
    (hw : ∀ n, 1 ≤ n → 0 < w n) (hmono : ∀ n, 1 ≤ n → w n ≤ w (n + 1))
    (hwtop : Tendsto w atTop atTop) :
    Tendsto (fun n => 1 / w n * ∑ k ∈ Icc 1 n, w k * u k) atTop (𝓝 0) := by
  obtain ⟨s, hs⟩ := hu
  have hIcc : ∀ (f : ℕ → ℝ) n, ∑ k ∈ Icc 1 (n + 1), f k = ∑ k ∈ range (n + 1), f (k + 1) := by
    intro f n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ _ (n + 1)]
  have hu' : Tendsto (fun n => ∑ k ∈ range n, u (k + 1)) atTop (𝓝 s) := by
    have h := hs.comp (tendsto_add_atTop_nat 1)
    rw [← tendsto_add_atTop_iff_nat 1]
    refine h.congr fun n => ?_
    simp only [Function.comp]
    rw [hIcc u n]
  have hcore := partiel2425_kronecker_core (fun k => u (k + 1)) (fun k => w (k + 1)) s hu'
    (fun n => hw (n + 1) (by omega))
    (monotone_nat_of_le_succ fun n => hmono (n + 1) (by omega))
    (hwtop.comp (tendsto_add_atTop_nat 1))
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hcore.congr fun n => ?_
  rw [hIcc (fun k => w k * u k) n, one_div, inv_mul_eq_div]

/-- The telescoping chain displayed in the solution of question 2. -/
theorem source_partiel2425_bracket_telescoping (a : ℕ → ℝ) (ha0 : a 0 = 1)
    (hmono : Monotone a) (n : ℕ) :
    ∑ k ∈ range n, (a (k + 1) - a k) / a (k + 1) ^ 2 ≤
        ∑ k ∈ range n, (a (k + 1) - a k) / (a (k + 1) * a k) ∧
      ∑ k ∈ range n, (a (k + 1) - a k) / (a (k + 1) * a k) =
        ∑ k ∈ range n, (1 / a k - 1 / a (k + 1)) ∧
      ∑ k ∈ range n, (1 / a k - 1 / a (k + 1)) = 1 / a 0 - 1 / a n ∧
      1 / a 0 - 1 / a n = 1 - 1 / a n ∧
      1 - 1 / a n ≤ 1 := by
  have hpos : ∀ k, 0 < a k := fun k => by
    have := hmono (Nat.zero_le k); rw [ha0] at this; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine sum_le_sum fun k _ => ?_
    have h1 := hpos k
    have h2 := hpos (k + 1)
    have h3 : a k ≤ a (k + 1) := hmono (Nat.le_succ k)
    rw [sq]
    exact div_le_div_of_nonneg_left (sub_nonneg.2 h3) (mul_pos h2 h1)
      (mul_le_mul_of_nonneg_left h3 h2.le)
  · refine sum_congr rfl fun k _ => ?_
    have h1 := (hpos k).ne'
    have h2 := (hpos (k + 1)).ne'
    field_simp
  · exact sum_range_sub' (fun k => 1 / a k) n
  · rw [ha0, div_one]
  · have := hpos n
    have : 0 < 1 / a n := by positivity
    linarith

/-- The alternative series–integral comparison of the solution of question 2. -/
theorem source_partiel2425_bracket_integral_comparison (a : ℕ → ℝ) (ha0 : a 0 = 1)
    (hmono : Monotone a) (n : ℕ) :
    ∑ k ∈ range n, (a (k + 1) - a k) / a (k + 1) ^ 2 ≤ ∫ x in a 0..a n, x ^ (-2 : ℤ) ∧
      ∫ x in a 0..a n, x ^ (-2 : ℤ) = 1 - 1 / a n ∧
      1 - 1 / a n ≤ 1 := by
  have hpos : ∀ k, 0 < a k := fun k => by
    have := hmono (Nat.zero_le k); rw [ha0] at this; linarith
  have hnot0 : ∀ i j, (0 : ℝ) ∉ Set.uIcc (a i) (a j) := by
    intro i j h
    rcases Set.mem_uIcc.1 h with h | h
    · linarith [hpos i, h.1]
    · linarith [hpos j, h.1]
  have hint : ∀ i j, IntervalIntegrable (fun x : ℝ => x ^ (-2 : ℤ)) MeasureTheory.volume
      (a i) (a j) := fun i j =>
    intervalIntegral.intervalIntegrable_zpow (Or.inr (hnot0 i j))
  have hval : ∫ x in a 0..a n, x ^ (-2 : ℤ) = 1 - 1 / a n := by
    rw [integral_zpow (Or.inr ⟨by norm_num, hnot0 0 n⟩), ha0]
    have := (hpos n).ne'
    norm_num
    field_simp
    ring
  refine ⟨?_, hval, ?_⟩
  · rw [← intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hint k (k + 1))]
    refine sum_le_sum fun k _ => ?_
    have h3 : a k ≤ a (k + 1) := hmono (Nat.le_succ k)
    have hconst : ∫ _x in a k..a (k + 1), (a (k + 1) ^ 2)⁻¹ =
        (a (k + 1) - a k) / a (k + 1) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on h3 intervalIntegrable_const (hint k (k + 1)) ?_
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le (hpos k) hx.1
    rw [zpow_neg, zpow_two, ← sq]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hx0.le hx.2 2)
  · have := hpos n
    have : 0 < 1 / a n := by positivity
    linarith


variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The source process `U_n = ∑_{k=1}^n (ΔM)_k/(1+⟨M⟩_k)` (Lean: the source
increment `k+1` is `M (k+1) - M k`, normalised by `1 + ⟨M⟩_{k+1}`). -/
noncomputable def partiel2425U (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (M : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, (M (k + 1) ω - M k ω) / (1 + obliqueBracket ℱ μ M (k + 1) ω)

theorem partiel2425_bracket_zero (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (ω : Ω) :
    obliqueBracket ℱ μ M 0 ω = 0 := by
  simp [obliqueBracket]

theorem partiel2425_bracket_succ (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    obliqueBracket ℱ μ M (k + 1) ω =
      obliqueBracket ℱ μ M k ω + obliqueBracketIncrement ℱ μ M k ω := by
  simp [obliqueBracket, sum_range_succ]

/-- Predictability of the bracket: `⟨M⟩_{k+1}` is `ℱ_k`-measurable. -/
theorem partiel2425_bracket_succ_stronglyMeasurable (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (k : ℕ) : StronglyMeasurable[ℱ k] (obliqueBracket ℱ μ M (k + 1)) := by
  rw [obliqueBracket]
  refine Finset.stronglyMeasurable_sum (range (k + 1)) fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  simpa [obliqueBracketIncrement] using (stronglyMeasurable_condExp.mono (ℱ.mono hjk))

theorem partiel2425_bracket_stronglyMeasurable (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (n : ℕ) : StronglyMeasurable[ℱ n] (obliqueBracket ℱ μ M n) := by
  rw [obliqueBracket]
  refine Finset.stronglyMeasurable_sum (range n) fun j hj => ?_
  have hjk : j ≤ n := (mem_range.mp hj).le
  simpa [obliqueBracketIncrement] using (stronglyMeasurable_condExp.mono (ℱ.mono hjk))

theorem partiel2425_integrable_bracket [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (n : ℕ) : Integrable (obliqueBracket ℱ μ M n) μ := by
  unfold obliqueBracket
  exact integrable_finsetSum' (range n) fun k _ => integrable_condExp

theorem partiel2425_U_increment (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (k : ℕ) :
    partiel2425U ℱ μ M (k + 1) - partiel2425U ℱ μ M k =
      fun ω => (M (k + 1) ω - M k ω) / (1 + obliqueBracket ℱ μ M (k + 1) ω) := by
  funext ω
  simp [partiel2425U, sum_range_succ]

theorem partiel2425_U_zero (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) :
    partiel2425U ℱ μ M 0 = 0 := by
  funext ω; simp [partiel2425U]

theorem partiel2425_U_stronglyMeasurable (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : StronglyAdapted ℱ M) (n : ℕ) :
    StronglyMeasurable[ℱ n] (partiel2425U ℱ μ M n) := by
  unfold partiel2425U
  refine Finset.stronglyMeasurable_fun_sum (range n) fun k hk => ?_
  have hkn : k + 1 ≤ n := mem_range.mp hk
  have h1 : Measurable[ℱ n] (M (k + 1)) := ((hM (k + 1)).mono (ℱ.mono hkn)).measurable
  have h2 : Measurable[ℱ n] (M k) := ((hM k).mono (ℱ.mono (by omega))).measurable
  have h3 : Measurable[ℱ n] (obliqueBracket ℱ μ M (k + 1)) :=
    ((partiel2425_bracket_succ_stronglyMeasurable ℱ M k).mono (ℱ.mono (by omega))).measurable
  exact ((h1.sub h2).div (h3.const_add 1)).stronglyMeasurable

/-- Martingale increments have zero conditional mean. -/
theorem partiel2425_condExp_increment_zero [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ) (k : ℕ) :
    μ[M (k + 1) - M k | ℱ k] =ᵐ[μ] 0 := by
  have h1 := hM.condExp_ae_eq (Nat.le_succ k)
  have h2 : μ[M k | ℱ k] = M k :=
    condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k) (hM.integrable k)
  filter_upwards [condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k), h1] with ω h h'
  rw [h, Pi.sub_apply, h', h2]
  simp

/-- **Question 1** (with solution, lines 466–478): `U` is adapted, its squared
increments are dominated by those of `M`, each `U_n` is in `L²` (hence `L¹`), the
conditional increment is `(1+⟨M⟩_n)⁻¹ E((ΔM)_n | ℱ_{n-1}) = 0`, and `U` is a
square-integrable martingale. -/
theorem source_partiel2425_U_martingale [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) :
    (∀ n, StronglyMeasurable[ℱ n] (partiel2425U ℱ μ M n)) ∧
    (∀ k, ∀ᵐ ω ∂μ, (M (k + 1) ω - M k ω) ^ 2 / (1 + obliqueBracket ℱ μ M (k + 1) ω) ^ 2 ≤
        (M (k + 1) ω - M k ω) ^ 2) ∧
    (∀ n, MemLp (partiel2425U ℱ μ M n) 2 μ ∧ Integrable (partiel2425U ℱ μ M n) μ) ∧
    (∀ k, μ[partiel2425U ℱ μ M (k + 1) - partiel2425U ℱ μ M k | ℱ k] =ᵐ[μ]
        fun ω => (1 + obliqueBracket ℱ μ M (k + 1) ω)⁻¹ * μ[M (k + 1) - M k | ℱ k] ω) ∧
    (∀ k, μ[partiel2425U ℱ μ M (k + 1) - partiel2425U ℱ μ M k | ℱ k] =ᵐ[μ] 0) ∧
    Martingale (partiel2425U ℱ μ M) ℱ μ := by
  set A := obliqueBracket ℱ μ M with hA
  set U := partiel2425U ℱ μ M with hU
  have hAnn : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ A n ω :=
    ae_all_iff.2 fun n => obliqueBracket_nonneg_ae ℱ M n
  have hsm : ∀ n, StronglyMeasurable[ℱ n] (U n) :=
    partiel2425_U_stronglyMeasurable ℱ M hM.stronglyAdapted
  -- the predictable multiplier
  set g : ℕ → Ω → ℝ := fun k ω => (1 + A (k + 1) ω)⁻¹ with hg
  have hgsm : ∀ k, StronglyMeasurable[ℱ k] (g k) := fun k =>
    ((measurable_const.add (partiel2425_bracket_succ_stronglyMeasurable ℱ M k).measurable).inv
      ).stronglyMeasurable
  have hgb : ∀ k, ∀ᵐ ω ∂μ, ‖g k ω‖ ≤ 1 := fun k => by
    filter_upwards [hAnn] with ω hω
    have h1 : 1 ≤ 1 + A (k + 1) ω := by linarith [hω (k + 1)]
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith)), hg]
    exact inv_le_one_of_one_le₀ h1
  have hinc : ∀ k, U (k + 1) - U k = g k * (M (k + 1) - M k) := fun k => by
    rw [hU, partiel2425_U_increment]
    funext ω; simp [hg, hA, div_eq_inv_mul]
  have hdom : ∀ k, ∀ᵐ ω ∂μ, (M (k + 1) ω - M k ω) ^ 2 / (1 + A (k + 1) ω) ^ 2 ≤
      (M (k + 1) ω - M k ω) ^ 2 := fun k => by
    filter_upwards [hAnn] with ω hω
    have h1 : 1 ≤ (1 + A (k + 1) ω) ^ 2 := one_le_pow₀ (by linarith [hω (k + 1)])
    exact div_le_self (sq_nonneg _) h1
  have hincL2 : ∀ k, MemLp (U (k + 1) - U k) 2 μ := fun k => by
    rw [hinc k]
    refine MemLp.of_le ((hL2 (k + 1)).sub (hL2 k)) ?_ ?_
    · exact ((hgsm k).mono (ℱ.le k)).aestronglyMeasurable.mul
        ((hL2 (k + 1)).sub (hL2 k)).aestronglyMeasurable
    · filter_upwards [hgb k] with ω hω
      simp only [Pi.mul_apply, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hω
  have hL2U : ∀ n, MemLp (U n) 2 μ := fun n => by
    induction n with
    | zero => rw [hU, partiel2425_U_zero]; exact MemLp.zero
    | succ n ih =>
        have : U (n + 1) = U n + (U (n + 1) - U n) := by abel
        rw [this]; exact ih.add (hincL2 n)
  have hcond : ∀ k, μ[U (k + 1) - U k | ℱ k] =ᵐ[μ]
      fun ω => (1 + A (k + 1) ω)⁻¹ * μ[M (k + 1) - M k | ℱ k] ω := fun k => by
    rw [hinc k]
    exact condExp_stronglyMeasurable_mul_of_bound (ℱ.le k) (hgsm k)
      ((hM.integrable (k + 1)).sub (hM.integrable k)) 1 (hgb k)
  have hzero : ∀ k, μ[U (k + 1) - U k | ℱ k] =ᵐ[μ] 0 := fun k => by
    filter_upwards [hcond k, partiel2425_condExp_increment_zero ℱ M hM k] with ω h h'
    rw [h, h']; simp
  refine ⟨hsm, hdom, fun n => ⟨hL2U n, (hL2U n).integrable one_le_two⟩, hcond, hzero, ?_⟩
  exact martingale_of_condExp_sub_eq_zero_nat hsm
    (fun n => (hL2U n).integrable one_le_two) hzero

/-- The bracket increments of `U` (solution of question 2, lines 479–490). -/
theorem partiel2425_U_bracketIncrement [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hL2 : ∀ n, MemLp (M n) 2 μ) (k : ℕ) :
    obliqueBracketIncrement ℱ μ (partiel2425U ℱ μ M) k =ᵐ[μ]
      fun ω => obliqueBracketIncrement ℱ μ M k ω / (1 + obliqueBracket ℱ μ M (k + 1) ω) ^ 2 := by
  set A := obliqueBracket ℱ μ M with hA
  have hAnn : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ A n ω :=
    ae_all_iff.2 fun n => obliqueBracket_nonneg_ae ℱ M n
  set h : Ω → ℝ := fun ω => ((1 + A (k + 1) ω) ^ 2)⁻¹ with hh
  have hhsm : StronglyMeasurable[ℱ k] h :=
    (((measurable_const.add
      (partiel2425_bracket_succ_stronglyMeasurable ℱ M k).measurable).pow_const 2).inv
      ).stronglyMeasurable
  have hhb : ∀ᵐ ω ∂μ, ‖h ω‖ ≤ 1 := by
    filter_upwards [hAnn] with ω hω
    have h1 : 1 ≤ (1 + A (k + 1) ω) ^ 2 := one_le_pow₀ (by linarith [hω (k + 1)])
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith)), hh]
    exact inv_le_one_of_one_le₀ h1
  have hsq : (fun ω => (partiel2425U ℱ μ M (k + 1) ω - partiel2425U ℱ μ M k ω) ^ 2) =
      h * fun ω => (M (k + 1) ω - M k ω) ^ 2 := by
    funext ω
    have := congrFun (partiel2425_U_increment (μ := μ) ℱ M k) ω
    simp only [Pi.sub_apply] at this
    rw [this, Pi.mul_apply, hh, div_pow, div_eq_inv_mul]
  have hint : Integrable (fun ω => (M (k + 1) ω - M k ω) ^ 2) μ :=
    ((hL2 (k + 1)).sub (hL2 k)).integrable_sq
  unfold obliqueBracketIncrement
  rw [hsq]
  filter_upwards [condExp_stronglyMeasurable_mul_of_bound (ℱ.le k) hhsm hint 1 hhb] with ω hω
  rw [hω, Pi.mul_apply, hh, div_eq_inv_mul]

/-- From `⨆ ofReal f = ⊤` and monotonicity, `f → ∞`. -/
theorem partiel2425_tendsto_of_iSup_top (f : ℕ → ℝ) (hf : Monotone f)
    (htop : (⨆ n, ENNReal.ofReal (f n)) = ⊤) : Tendsto f atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone hf fun b => ?_
  by_contra hcon
  push Not at hcon
  have : (⨆ n, ENNReal.ofReal (f n)) ≤ ENNReal.ofReal b :=
    iSup_le fun n => ENNReal.ofReal_le_ofReal (hcon n).le
  rw [htop] at this
  exact ENNReal.ofReal_ne_top (top_le_iff.1 this)

/-- **Question 2** with its solution (lines 191–192, 479–498): almost surely, for
all `n`, `⟨U⟩_n = ∑_{k=1}^n E((ΔM)_k² | ℱ_{k-1})/(1+⟨M⟩_k)² = ∑_{k=1}^n
(a_k-a_{k-1})/a_k²` with `a_k = 1+⟨M⟩_k > 0`, `⟨U⟩_∞ = ∑_{k≥1}(a_k-a_{k-1})/a_k²`,
each partial sum is `≤ 1 - 1/a_n ≤ 1`, and `⟨U⟩_∞ ≤ 1`. -/
theorem source_partiel2425_U_bracket [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hL2 : ∀ n, MemLp (M n) 2 μ) :
    ∀ᵐ ω ∂μ,
      (∀ k, 0 < 1 + obliqueBracket ℱ μ M k ω) ∧
      (∀ n, obliqueBracket ℱ μ (partiel2425U ℱ μ M) n ω =
        ∑ k ∈ range n, obliqueBracketIncrement ℱ μ M k ω /
          (1 + obliqueBracket ℱ μ M (k + 1) ω) ^ 2) ∧
      (∀ n, obliqueBracket ℱ μ (partiel2425U ℱ μ M) n ω =
        ∑ k ∈ range n, ((1 + obliqueBracket ℱ μ M (k + 1) ω) - (1 + obliqueBracket ℱ μ M k ω)) /
          (1 + obliqueBracket ℱ μ M (k + 1) ω) ^ 2) ∧
      obliqueBracketInfinity (μ := μ) ℱ (partiel2425U ℱ μ M) ω =
        ∑' k, ENNReal.ofReal (((1 + obliqueBracket ℱ μ M (k + 1) ω) -
          (1 + obliqueBracket ℱ μ M k ω)) / (1 + obliqueBracket ℱ μ M (k + 1) ω) ^ 2) ∧
      (∀ n, obliqueBracket ℱ μ (partiel2425U ℱ μ M) n ω ≤
        1 - 1 / (1 + obliqueBracket ℱ μ M n ω)) ∧
      obliqueBracketInfinity (μ := μ) ℱ (partiel2425U ℱ μ M) ω ≤ 1 := by
  set A := obliqueBracket ℱ μ M with hA
  have hinc := ae_all_iff.2 fun k => partiel2425_U_bracketIncrement ℱ M hL2 k
  filter_upwards [hinc, obliqueBracket_increasing_and_nonneg_ae (μ := μ) ℱ M]
    with ω hω hmon
  obtain ⟨hmono, hnn⟩ := hmon
  set a : ℕ → ℝ := fun k => 1 + A k ω with ha
  have ha0 : a 0 = 1 := by simp [ha, hA, partiel2425_bracket_zero]
  have hamono : Monotone a := fun i j hij => by simp only [ha]; linarith [hmono hij]
  have hpos : ∀ k, 0 < a k := fun k => by simp only [ha]; linarith [hnn k]
  have h1 : ∀ n, obliqueBracket ℱ μ (partiel2425U ℱ μ M) n ω =
      ∑ k ∈ range n, obliqueBracketIncrement ℱ μ M k ω / (1 + A (k + 1) ω) ^ 2 := by
    intro n
    rw [obliqueBracket, Finset.sum_apply]
    exact sum_congr rfl fun k _ => hω k
  have h2 : ∀ n, obliqueBracket ℱ μ (partiel2425U ℱ μ M) n ω =
      ∑ k ∈ range n, (a (k + 1) - a k) / a (k + 1) ^ 2 := by
    intro n
    rw [h1 n]
    refine sum_congr rfl fun k _ => ?_
    simp only [ha, hA, partiel2425_bracket_succ ℱ M k ω]
    ring
  have hterm : ∀ k, 0 ≤ (a (k + 1) - a k) / a (k + 1) ^ 2 := fun k =>
    div_nonneg (sub_nonneg.2 (hamono (Nat.le_succ k))) (sq_nonneg _)
  have h3 : obliqueBracketInfinity (μ := μ) ℱ (partiel2425U ℱ μ M) ω =
      ∑' k, ENNReal.ofReal ((a (k + 1) - a k) / a (k + 1) ^ 2) := by
    rw [ENNReal.tsum_eq_iSup_nat, obliqueBracketInfinity]
    refine iSup_congr fun n => ?_
    rw [h2 n, ENNReal.ofReal_sum_of_nonneg fun k _ => hterm k]
  have h4 : ∀ n, obliqueBracket ℱ μ (partiel2425U ℱ μ M) n ω ≤ 1 - 1 / a n := by
    intro n
    obtain ⟨b1, b2, b3, b4, -⟩ := source_partiel2425_bracket_telescoping a ha0 hamono n
    rw [h2 n]; linarith
  have h5 : obliqueBracketInfinity (μ := μ) ℱ (partiel2425U ℱ μ M) ω ≤ 1 := by
    refine iSup_le fun n => ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ((h4 n).trans ?_)
    have := hpos n
    have : 0 < 1 / a n := by positivity
    linarith
  exact ⟨hpos, h1, h2, h3, h4, h5⟩

/-- **Question 3** with its solution (lines 193, 499–503): `sup_n E(U_n²) =
E⟨U⟩_∞ ≤ 1`, so `U` is bounded in `L²`, converges almost surely and in `L²` to an
`L²` limit. -/
theorem source_partiel2425_U_converges [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ) :
    (⨆ n, ∫⁻ ω, ENNReal.ofReal (partiel2425U ℱ μ M n ω ^ 2) ∂μ) =
        ∫⁻ ω, obliqueBracketInfinity (μ := μ) ℱ (partiel2425U ℱ μ M) ω ∂μ ∧
    (⨆ n, ∫⁻ ω, ENNReal.ofReal (partiel2425U ℱ μ M n ω ^ 2) ∂μ) ≤ 1 ∧
    ∃ L : Ω → ℝ, MemLp L 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => partiel2425U ℱ μ M n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (partiel2425U ℱ μ M n - L) 2 μ) atTop (𝓝 0) := by
  obtain ⟨-, -, hL2U', -, -, hUm⟩ := source_partiel2425_U_martingale ℱ M hM hL2
  have hL2U : ∀ n, MemLp (partiel2425U ℱ μ M n) 2 μ := fun n => (hL2U' n).1
  have hid := lintegral_obliqueBracketInfinity_eq_sup_moment_sub_initial ℱ _ hUm hL2U
  have hz : (∫⁻ ω, ENNReal.ofReal (partiel2425U ℱ μ M 0 ω ^ 2) ∂μ) = 0 := by
    simp [partiel2425_U_zero]
  have hsup : (⨆ n, ∫⁻ ω, ENNReal.ofReal (partiel2425U ℱ μ M n ω ^ 2) ∂μ) =
      ∫⁻ ω, obliqueBracketInfinity (μ := μ) ℱ (partiel2425U ℱ μ M) ω ∂μ := by
    rw [hid, hz, tsub_zero]
  have hle : (⨆ n, ∫⁻ ω, ENNReal.ofReal (partiel2425U ℱ μ M n ω ^ 2) ∂μ) ≤ 1 := by
    rw [hsup]
    calc ∫⁻ ω, obliqueBracketInfinity (μ := μ) ℱ (partiel2425U ℱ μ M) ω ∂μ
        ≤ ∫⁻ _ω, (1 : ℝ≥0∞) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [source_partiel2425_U_bracket ℱ M hL2] with ω hω
          exact hω.2.2.2.2.2
      _ = 1 := by simp
  obtain ⟨L, hL, hae, hconv, -⟩ := l2Bounded_martingale_full_source_theorem ℱ _ hUm
    (lt_of_le_of_lt hle ENNReal.one_lt_top)
  exact ⟨hsup, hle, L, hL, hae, hconv⟩

/-- **Question 4** with its solution (lines 194–195, 504–509): almost surely,
`U_n = ∑_{k=1}^n u_k` with `u_k = U_k-U_{k-1}`, `∑_{k=1}^n w_k u_k = M_n - M_0` for
`w_k = 1+⟨M⟩_k`, the weights are positive and nondecreasing, they tend to `∞` on
`{⟨M⟩_∞ = ∞}`, and there Kronecker's lemma gives `M_n/(1+⟨M⟩_n) → 0`. -/
theorem source_partiel2425_normalized_tendsto_zero [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) :
    ∀ᵐ ω ∂μ,
      (∀ n, partiel2425U ℱ μ M n ω =
        ∑ k ∈ range n, (partiel2425U ℱ μ M (k + 1) ω - partiel2425U ℱ μ M k ω)) ∧
      (∀ n, ∑ k ∈ range n, (1 + obliqueBracket ℱ μ M (k + 1) ω) *
        (partiel2425U ℱ μ M (k + 1) ω - partiel2425U ℱ μ M k ω) = M n ω - M 0 ω) ∧
      (∀ n, 0 < 1 + obliqueBracket ℱ μ M n ω) ∧
      Monotone (fun n => 1 + obliqueBracket ℱ μ M n ω) ∧
      (obliqueBracketInfinity (μ := μ) ℱ M ω = ⊤ →
        Tendsto (fun n => 1 + obliqueBracket ℱ μ M n ω) atTop atTop) ∧
      (obliqueBracketInfinity (μ := μ) ℱ M ω = ⊤ →
        Tendsto (fun n => M n ω / (1 + obliqueBracket ℱ μ M n ω)) atTop (𝓝 0)) := by
  obtain ⟨-, -, L, -, hae, -⟩ := source_partiel2425_U_converges ℱ M hM hL2
  filter_upwards [hae, obliqueBracket_increasing_and_nonneg_ae (μ := μ) ℱ M] with ω hconv hmon
  obtain ⟨hmono, hnn⟩ := hmon
  set A := obliqueBracket ℱ μ M with hA
  set U := partiel2425U ℱ μ M with hU
  have hpos : ∀ n, 0 < 1 + A n ω := fun n => by linarith [hnn n]
  have hsum : ∀ n, U n ω = ∑ k ∈ range n, (U (k + 1) ω - U k ω) := by
    intro n
    rw [sum_range_sub (fun k => U k ω) n, hU, partiel2425_U_zero]; simp
  have hwu : ∀ k, (1 + A (k + 1) ω) * (U (k + 1) ω - U k ω) = M (k + 1) ω - M k ω := by
    intro k
    have := congrFun (partiel2425_U_increment (μ := μ) ℱ M k) ω
    simp only [Pi.sub_apply] at this
    rw [hU, this, mul_div_cancel₀ _ (hpos (k + 1)).ne']
  have hid : ∀ n, ∑ k ∈ range n, (1 + A (k + 1) ω) * (U (k + 1) ω - U k ω) = M n ω - M 0 ω := by
    intro n
    rw [sum_congr rfl fun k _ => hwu k, sum_range_sub (fun k => M k ω) n]
  have hwmono : Monotone (fun n => 1 + A n ω) := fun i j hij => by
    simp only; linarith [hmono hij]
  have hwtop : obliqueBracketInfinity (μ := μ) ℱ M ω = ⊤ →
      Tendsto (fun n => 1 + A n ω) atTop atTop := fun htop =>
    tendsto_atTop_add_const_left _ 1 (partiel2425_tendsto_of_iSup_top _ hmono htop)
  refine ⟨hsum, hid, hpos, hwmono, hwtop, fun htop => ?_⟩
  have hw := hwtop htop
  have hu : Tendsto (fun n => ∑ k ∈ range n, (U (k + 1) ω - U k ω)) atTop (𝓝 (L ω)) := by
    refine hconv.congr fun n => ?_
    rw [← hsum n]
  have hcore := partiel2425_kronecker_core (fun k => U (k + 1) ω - U k ω)
    (fun k => 1 + A (k + 1) ω) (L ω) hu (fun n => hpos (n + 1))
    (fun i j hij => hwmono (Nat.succ_le_succ hij)) (hw.comp (tendsto_add_atTop_nat 1))
  have h1 : Tendsto (fun n => (M (n + 1) ω - M 0 ω) / (1 + A (n + 1) ω)) atTop (𝓝 0) := by
    refine hcore.congr fun n => ?_
    rw [hid (n + 1)]
  have h2 : Tendsto (fun n => M 0 ω / (1 + A (n + 1) ω)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hw.comp (tendsto_add_atTop_nat 1))
  rw [← tendsto_add_atTop_iff_nat 1]
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun n => ?_
  rw [← add_div, sub_add_cancel]

/-- **Question 5** with its solution (lines 196–197, 510–513): on
`{⟨M⟩_∞ = ∞}`, almost surely `⟨M⟩_n/(1+⟨M⟩_n) → 1` and `M_n/⟨M⟩_n → 0`. -/
theorem source_partiel2425_bracket_slln [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) :
    ∀ᵐ ω ∂μ, obliqueBracketInfinity (μ := μ) ℱ M ω = ⊤ →
      Tendsto (fun n => obliqueBracket ℱ μ M n ω / (1 + obliqueBracket ℱ μ M n ω)) atTop
          (𝓝 1) ∧
        Tendsto (fun n => M n ω / obliqueBracket ℱ μ M n ω) atTop (𝓝 0) := by
  filter_upwards [source_partiel2425_normalized_tendsto_zero ℱ M hM hL2] with ω hω htop
  obtain ⟨-, -, hpos, -, hwtop, hlim⟩ := hω
  set A := obliqueBracket ℱ μ M with hA
  have hw := hwtop htop
  have hinv : Tendsto (fun n => 1 / (1 + A n ω)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hw
  have hratio : Tendsto (fun n => A n ω / (1 + A n ω)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    have := (hpos n).ne'
    field_simp
    ring
  refine ⟨hratio, ?_⟩
  have hAtop : Tendsto (fun n => A n ω) atTop atTop := by
    have := tendsto_atTop_add_const_left _ (-1) hw
    simpa using this
  have hev : ∀ᶠ n in atTop, 0 < A n ω := hAtop.eventually_gt_atTop 0
  have hr2 : Tendsto (fun n => (1 + A n ω) / A n ω) atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_zero.comp hAtop).const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hev] with n hn
    simp only [Function.comp]
    field_simp
    ring
  have := hlim htop |>.mul hr2
  rw [zero_mul] at this
  refine this.congr' ?_
  filter_upwards [hev] with n hn
  have := (hpos n).ne'
  field_simp

/-- **Question 6** with its (corrected) solution (lines 198–206, 514–516): for
independent square-integrable `Z_n` (Lean: `Z k` is the source `Z_{k+1}`) with
`∑ σ_n² = ∞`, the centred partial sums form a square-integrable martingale for
their natural filtration with deterministic bracket `∑_{k≤n} σ_k²`, and
`M_n/(σ_1²+⋯+σ_n²) → 0` almost surely. -/
theorem source_partiel2425_independent_slln {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (h2 : ∀ n, MemLp (Z n) 2 P)
    (hdiv : ∑' n, ENNReal.ofReal (variance (Z n) P) = ⊤) :
    let Y : ℕ → Ω → ℝ := fun k ω => Z k ω - ∫ x, Z k x ∂P
    ∃ hY : ∀ n, Measurable (Y n),
      Martingale (simpleWalkPath Y) (simpleWalkIncrementFiltration Y hY) P ∧
      (∀ n, MemLp (simpleWalkPath Y n) 2 P) ∧
      (∀ n, obliqueBracket (simpleWalkIncrementFiltration Y hY) P (simpleWalkPath Y) n =ᵐ[P]
        fun _ => ∑ k ∈ range n, variance (Z k) P) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => (∑ k ∈ range n, (Z k ω - ∫ x, Z k x ∂P)) /
        ∑ k ∈ range n, variance (Z k) P) atTop (𝓝 0) := by
  intro Y
  have hY : ∀ n, Measurable (Y n) := fun n => (hm n).sub_const _
  have hiY : iIndepFun Y P := hi.comp (fun k x => x - ∫ x, Z k x ∂P) fun k =>
    measurable_id.sub_const _
  have h2Y : ∀ n, MemLp (Y n) 2 P := fun n => (h2 n).sub (memLp_const _)
  have hmeanY : ∀ n, ∫ ω, Y n ω ∂P = 0 := fun n => by
    simp only [Y]
    rw [integral_sub ((h2 n).integrable one_le_two) (integrable_const _), integral_const]
    simp
  obtain ⟨-, hMart, hL2M, hB⟩ := source_independent_sum_bracket P Y hY hiY h2Y hmeanY
  have hvar : ∀ k, ∫ ω, Y k ω ^ 2 ∂P = variance (Z k) P := fun k => by
    rw [variance_eq_integral (hm k).aemeasurable]
  have hB' : ∀ n, obliqueBracket (simpleWalkIncrementFiltration Y hY) P (simpleWalkPath Y) n =ᵐ[P]
      fun _ => ∑ k ∈ range n, variance (Z k) P := fun n => by
    filter_upwards [hB n] with ω hω
    rw [hω]; simp only [hvar]
  refine ⟨hY, hMart, hL2M, hB', ?_⟩
  set F := simpleWalkIncrementFiltration Y hY
  set s : ℕ → ℝ := fun n => ∑ k ∈ range n, variance (Z k) P with hs
  have hstop : (⨆ n, ENNReal.ofReal (s n)) = ⊤ := by
    rw [← hdiv, ENNReal.tsum_eq_iSup_nat]
    refine iSup_congr fun n => ?_
    rw [hs, ENNReal.ofReal_sum_of_nonneg fun k _ => variance_nonneg _ _]
  filter_upwards [source_partiel2425_bracket_slln F (simpleWalkPath Y) hMart hL2M,
    ae_all_iff.2 hB'] with ω hω hBω
  have htop : obliqueBracketInfinity (μ := P) F (simpleWalkPath Y) ω = ⊤ := by
    rw [obliqueBracketInfinity, ← hstop]
    exact iSup_congr fun n => by rw [hBω n]
  refine (hω htop).2.congr fun n => ?_
  rw [hBω n]
  simp [simpleWalkPath, Y]

/-- **Question 6, particular case** (lines 207–208): independent, centred, reduced
`Z_n` satisfy `(Z_1+⋯+Z_n)/n → 0` almost surely. -/
theorem source_partiel2425_independent_centered_reduced_slln {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (h2 : ∀ n, MemLp (Z n) 2 P) (hmean : ∀ n, ∫ ω, Z n ω ∂P = 0)
    (hvar : ∀ n, variance (Z n) P = 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ k ∈ range n, Z k ω) / n) atTop (𝓝 0) := by
  have hdiv : ∑' n, ENNReal.ofReal (variance (Z n) P) = ⊤ := by
    simp only [hvar, ENNReal.ofReal_one]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  obtain ⟨-, -, -, -, h⟩ := source_partiel2425_independent_slln P Z hm hi h2 hdiv
  filter_upwards [h] with ω hω
  refine hω.congr fun n => ?_
  simp [hmean, hvar]

/-- **False literal, solution of question 6** (lines 514–516): the printed middle
term `∑_{k=1}^n E(Z_k² | ℱ_{k-1})` is not the bracket of the centred sums when the
means are nonzero. Model: `Z_k = 1 + ε_k` with independent symmetric signs
`ε_k = ±1` (so `m_k = 1`, `σ_k² = 1`, `∑ σ_k² = ∞`, all hypotheses of question 6
hold); then a.s. `⟨M⟩_1 = σ_1² = 1` while `E(Z_1² | ℱ_0) = 2`. The corrected
identity `⟨M⟩_n = ∑_{k≤n} E((Z_k-m_k)² | ℱ_{k-1}) = ∑_{k≤n} σ_k²` is part of
`source_partiel2425_independent_slln`. -/
theorem source_partiel2425_printed_uncentered_bracket_counterexample :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => sourceSymmetricTwoPoint 1)
    let Z : ℕ → (ℕ → ℝ) → ℝ := fun k ω => 1 + ω k
    let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω => ω k
    let F := simpleWalkIncrementFiltration X (fun k => measurable_pi_apply k)
    iIndepFun Z P ∧ (∀ k, Measurable (Z k)) ∧ (∀ k, MemLp (Z k) 2 P) ∧
      (∀ k, ∫ ω, Z k ω ∂P = 1) ∧ (∀ k, variance (Z k) P = 1) ∧
      (∑' k, ENNReal.ofReal (variance (Z k) P) = ⊤) ∧
      (∀ n ω, simpleWalkPath X n ω = ∑ k ∈ range n, (Z k ω - ∫ x, Z k x ∂P)) ∧
      ∀ᵐ ω ∂P, obliqueBracket F P (simpleWalkPath X) 1 ω = 1 ∧
        (∑ k ∈ range 1, P[fun ω => Z k ω ^ 2 | F k]) ω = 2 := by
  intro P Z X F
  have hmX : ∀ k, Measurable (X k) := fun k => measurable_pi_apply k
  have hmZ : ∀ k, Measurable (Z k) := fun k => (measurable_pi_apply k).const_add 1
  have hiX : iIndepFun X P := iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hiZ : iIndepFun Z P := hiX.comp (fun _ x => 1 + x) fun _ => measurable_id.const_add 1
  have hlaw (k : ℕ) : P.map (X k) = sourceSymmetricTwoPoint 1 :=
    Measure.infinitePi_map_eval _ k
  have hint (k : ℕ) (f : ℝ → ℝ) (hf : Measurable f) :
      ∫ ω, f (X k ω) ∂P = (f 1 + f (-1)) / 2 := by
    rw [← integral_map (hmX k).aemeasurable hf.aestronglyMeasurable, hlaw,
      sourceSymmetricTwoPoint_integral]
  have hbd (k : ℕ) : ∀ᵐ ω ∂P, |X k ω| ≤ 1 := by
    have h := sourceSymmetricTwoPoint_ae 1
    rw [← hlaw k] at h
    filter_upwards [ae_of_ae_map (hmX k).aemeasurable h] with ω hω
    rcases hω with h1 | h1 <;> simp [h1]
  have h2X (k : ℕ) : MemLp (X k) 2 P := by
    refine MemLp.of_bound (hmX k).aestronglyMeasurable 1 ?_
    filter_upwards [hbd k] with ω hω
    simpa [Real.norm_eq_abs] using hω
  have h2Z (k : ℕ) : MemLp (Z k) 2 P := by
    refine MemLp.of_bound (hmZ k).aestronglyMeasurable 2 ?_
    filter_upwards [hbd k] with ω hω
    simp only [Real.norm_eq_abs, Z]
    have : |X k ω| ≤ 1 := hω
    calc |1 + ω k| ≤ |1| + |ω k| := abs_add_le _ _
      _ ≤ 2 := by simp only [X] at this; rw [abs_one]; linarith
  have hmeanX (k : ℕ) : ∫ ω, X k ω ∂P = 0 := by
    have := hint k id measurable_id; simp only [id] at this; rw [this]; ring
  have hmeanZ (k : ℕ) : ∫ ω, Z k ω ∂P = 1 := by
    exact (hint k (fun x => 1 + x) (measurable_const.add measurable_id)).trans (by norm_num)
  have hvarZ (k : ℕ) : variance (Z k) P = 1 := by
    rw [variance_eq_integral (hmZ k).aemeasurable, hmeanZ k]
    exact (hint k (fun x => (1 + x - 1) ^ 2)
      ((measurable_const.add measurable_id).sub_const 1 |>.pow_const 2)).trans (by norm_num)
  have hsqZ (k : ℕ) : ∫ ω, Z k ω ^ 2 ∂P = 2 := by
    exact (hint k (fun x => (1 + x) ^ 2)
      ((measurable_const.add measurable_id).pow_const 2)).trans (by norm_num)
  have hdiv : ∑' k, ENNReal.ofReal (variance (Z k) P) = ⊤ := by
    simp only [hvarZ, ENNReal.ofReal_one]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  have hpath : ∀ n ω, simpleWalkPath X n ω = ∑ k ∈ range n, (Z k ω - ∫ x, Z k x ∂P) := by
    intro n ω; simp [simpleWalkPath, Z, X, hmeanZ]
  obtain ⟨-, -, -, hB⟩ := source_independent_sum_bracket P X hmX hiX h2X hmeanX
  have hX2 : ∫ ω, X 0 ω ^ 2 ∂P = 1 := by
    exact (hint 0 (fun x => x ^ 2) (measurable_id.pow_const 2)).trans (by norm_num)
  have hcond : P[fun ω => Z 0 ω ^ 2 | F 0] =ᵐ[P] fun _ => ∫ ω, Z 0 ω ^ 2 ∂P := by
    have hind := simpleWalkIncrement_independent_past P X hmX hiX 0
    have hb : (borel ℝ) = (inferInstance : MeasurableSpace ℝ) := BorelSpace.measurable_eq.symm
    rw [hb] at hind
    have hX0 : Measurable[MeasurableSpace.comap (X 0) inferInstance] (X 0) := comap_measurable _
    have hZ0 : Measurable[MeasurableSpace.comap (X 0) inferInstance] (fun ω => Z 0 ω ^ 2) :=
      (hX0.const_add 1).pow_const 2
    exact condExp_indep_eq (hmX 0).comap_le (F.le 0) hZ0.stronglyMeasurable hind
  refine ⟨hiZ, hmZ, h2Z, hmeanZ, hvarZ, hdiv, hpath, ?_⟩
  filter_upwards [hB 1, hcond] with ω h1 h2
  refine ⟨?_, ?_⟩
  · rw [h1]; simp [hX2]
  · simp only [range_one, sum_singleton]
    rw [h2, hsqZ]

/-- **Recall** (lines 180–183): `⟨M⟩_0 = 0`, `⟨M⟩_n = ∑_{k=1}^n E((ΔM)_k² | ℱ_{k-1})`
(Lean: source increment `k+1` conditioned on `ℱ k`), and `⟨M⟩_∞ = lim ⟨M⟩_n`
almost surely (as an extended nonnegative limit). -/
theorem source_partiel2425_bracket_recall (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) :
    obliqueBracket ℱ μ M 0 = 0 ∧
    (∀ n, obliqueBracket ℱ μ M n =
      ∑ k ∈ range n, μ[(fun ω => (M (k + 1) ω - M k ω) ^ 2) | ℱ k]) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun n => ENNReal.ofReal (obliqueBracket ℱ μ M n ω)) atTop
      (𝓝 (obliqueBracketInfinity (μ := μ) ℱ M ω)) :=
  ⟨by funext ω; exact partiel2425_bracket_zero ℱ M ω, fun _ => rfl,
    obliqueBracketENNReal_tendsto_infinity_ae ℱ M⟩

/-- Solution of question 1, lines 466–468 and the closing remark of lines
472–478: `(ΔM)_n` is `ℱ_n`-measurable, `⟨M⟩_n` is `ℱ_{n-1}`-measurable, hence `U_n`
is `ℱ_n`-measurable; and `U` is the discrete martingale transform of `M` by the
predictable integrand `H_k = (1+⟨M⟩_k)⁻¹`. -/
theorem source_partiel2425_U_measurability_transform (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : StronglyAdapted ℱ M) :
    (∀ n, StronglyMeasurable[ℱ (n + 1)] (M (n + 1) - M n)) ∧
    (∀ n, StronglyMeasurable[ℱ n] (obliqueBracket ℱ μ M (n + 1))) ∧
    (∀ n, StronglyMeasurable[ℱ n] (partiel2425U ℱ μ M n)) ∧
    (∀ n, StronglyMeasurable[ℱ n] (fun ω => (1 + obliqueBracket ℱ μ M (n + 1) ω)⁻¹)) ∧
    ∀ n, partiel2425U ℱ μ M n =
      discreteTransform (fun k ω => (1 + obliqueBracket ℱ μ M k ω)⁻¹) M n := by
  refine ⟨fun n => (hM (n + 1)).sub ((hM n).mono (ℱ.mono (Nat.le_succ n))),
    partiel2425_bracket_succ_stronglyMeasurable ℱ M,
    partiel2425_U_stronglyMeasurable ℱ M hM,
    fun n => ((partiel2425_bracket_succ_stronglyMeasurable ℱ M n).measurable.const_add 1
      ).inv.stronglyMeasurable, fun n => ?_⟩
  funext ω
  unfold partiel2425U discreteTransform
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ, ih, sum_Icc_succ_top (by omega)]
      simp [div_eq_inv_mul]

end ProSto.Martingales
