import ProSto.Martingales.SourceRecruitmentTheoremProof
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic

/-! Asymptotics of the recruitment problem, ch-martingales.tex lines 1119–1125:
`g_N(⌊xN⌋) → -x log x`, the maximal success probability tends to `1/e`, optimal thresholds
satisfy `m_N/N → 1/e`, and rejecting the first `⌊N/e⌋` candidates is asymptotically optimal.
`g_N(m) = recruitmentSuccessFormula N m = (m-1)/N ∑_{n=m}^N 1/(n-1)`. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped BigOperators
noncomputable section
namespace ProSto.Martingales

/-- `∑_{j=k}^{N-1} 1/j`. -/
def recruitmentHarmonicTail (N k : ℕ) : ℝ := ∑ j ∈ Finset.Ico k N, (1 : ℝ) / j

theorem recruitment_tail_lower (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    Real.log ((N : ℝ) / k) ≤ recruitmentHarmonicTail N k := by
  induction N, hkN using Nat.le_induction with
  | base =>
    have : (k : ℝ) ≠ 0 := by positivity
    simp [recruitmentHarmonicTail, this]
  | succ M hkM ih =>
    unfold recruitmentHarmonicTail at ih ⊢
    rw [Finset.sum_Ico_succ_top hkM]
    have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hsplit : Real.log (((M + 1 : ℕ) : ℝ) / k) =
        Real.log ((M : ℝ) / k) + Real.log (((M : ℝ) + 1) / M) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; push_cast; field_simp
    have hstep : Real.log (((M : ℝ) + 1) / M) ≤ 1 / M := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((M : ℝ) + 1) / M by positivity)
      have h2 : ((M : ℝ) + 1) / M - 1 = 1 / M := by field_simp; ring
      linarith
    rw [hsplit]; linarith

theorem recruitment_tail_upper_shift (k M : ℕ) (hk : 1 ≤ k) (hkM : k ≤ M) :
    ∑ j ∈ Finset.Ico (k + 1) (M + 1), (1 : ℝ) / j ≤ Real.log ((M : ℝ) / k) := by
  induction M, hkM using Nat.le_induction with
  | base =>
    have : (k : ℝ) ≠ 0 := by positivity
    simp [this]
  | succ M hkM ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hsplit : Real.log (((M + 1 : ℕ) : ℝ) / k) =
        Real.log ((M : ℝ) / k) + Real.log (((M : ℝ) + 1) / M) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; push_cast; field_simp
    have hstep : 1 / ((M : ℝ) + 1) ≤ Real.log (((M : ℝ) + 1) / M) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (M : ℝ) / (M + 1) by positivity)
      have h1 : Real.log ((M : ℝ) / (M + 1)) = -Real.log (((M : ℝ) + 1) / M) := by
        rw [← Real.log_inv, inv_div]
      have h2 : (M : ℝ) / (M + 1) - 1 = -(1 / ((M : ℝ) + 1)) := by field_simp; ring
      linarith
    rw [hsplit]; push_cast; linarith

theorem recruitment_tail_upper (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    recruitmentHarmonicTail N k ≤ 1 / k + Real.log ((N : ℝ) / k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog : 0 ≤ Real.log ((N : ℝ) / k) :=
    Real.log_nonneg (by rw [le_div_iff₀ hk0]; simpa using (show (k : ℝ) ≤ N by exact_mod_cast hkN))
  rcases Nat.eq_or_lt_of_le hkN with h | h
  · subst h
    have h0 : recruitmentHarmonicTail k k = 0 := by simp [recruitmentHarmonicTail]
    rw [h0]; linarith [one_div_nonneg.mpr hk0.le]
  · unfold recruitmentHarmonicTail
    rw [Finset.sum_eq_sum_Ico_succ_bot h]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    have h1 := recruitment_tail_upper_shift k M hk (by omega)
    have h2 : Real.log ((M : ℝ) / k) ≤ Real.log (((M + 1 : ℕ) : ℝ) / k) := by
      apply Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < M)) hk0)
      push_cast; gcongr; linarith
    linarith

theorem recruitment_formula_tail (N m : ℕ) (hm : 2 ≤ m) :
    recruitmentSuccessFormula N m = ((m - 1 : ℕ) : ℝ) / N * recruitmentHarmonicTail N (m - 1) := by
  rw [recruitmentSuccessFormula, recruitmentHarmonicTail, recruitment_harmonic_reindex N m hm]

/-- `negMulLog y = -y log y ≤ 1/e` for `y > 0`. -/
theorem recruitment_negMulLog_le (y : ℝ) (hy : 0 < y) : Real.negMulLog y ≤ (Real.exp 1)⁻¹ := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hz : 0 < y⁻¹ / Real.exp 1 := by positivity
  have h := Real.log_le_sub_one_of_pos hz
  rw [Real.log_div (by positivity) he.ne', Real.log_exp, Real.log_inv] at h
  rw [Real.negMulLog, neg_mul]
  have : -Real.log y ≤ y⁻¹ / Real.exp 1 := by linarith
  calc -(y * Real.log y) = y * (-Real.log y) := by ring
    _ ≤ y * (y⁻¹ / Real.exp 1) := mul_le_mul_of_nonneg_left this hy.le
    _ = (Real.exp 1)⁻¹ := by field_simp

/-- Two-sided bounds: `φ(k/N) ≤ g_N(k+1) ≤ 1/N + φ(k/N)` with `φ = negMulLog`. -/
theorem recruitment_formula_bounds (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    Real.negMulLog ((k : ℝ) / N) ≤ recruitmentSuccessFormula N (k + 1) ∧
    recruitmentSuccessFormula N (k + 1) ≤ 1 / N + Real.negMulLog ((k : ℝ) / N) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [recruitment_formula_tail N (k + 1) (by omega), Nat.add_sub_cancel]
  have hφ : Real.negMulLog ((k : ℝ) / N) = (k : ℝ) / N * Real.log ((N : ℝ) / k) := by
    rw [Real.negMulLog, ← inv_div, Real.log_inv]; ring
  rw [hφ]
  have hl := recruitment_tail_lower N k hk hkN
  have hu := recruitment_tail_upper N k hk hkN
  have hc : (0 : ℝ) ≤ k / N := by positivity
  constructor
  · exact mul_le_mul_of_nonneg_left hl hc
  · calc (k : ℝ) / N * recruitmentHarmonicTail N k
        ≤ (k : ℝ) / N * (1 / k + Real.log ((N : ℝ) / k)) := mul_le_mul_of_nonneg_left hu hc
      _ = 1 / N + (k : ℝ) / N * Real.log ((N : ℝ) / k) := by field_simp

/-- `g_N(m) ≤ 1/N + 1/e` for every threshold. -/
theorem recruitment_formula_le (N m : ℕ) (hm : 2 ≤ m) (hmN : m ≤ N) :
    recruitmentSuccessFormula N m ≤ 1 / N + (Real.exp 1)⁻¹ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have := (recruitment_formula_bounds N k (by omega) (by omega)).2
  have h2 := recruitment_negMulLog_le ((k : ℝ) / N)
    (div_pos (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast (by omega : 0 < N)))
  linarith

/-- Discrete derivative: `g_N(m+1) - g_N(m) = (∑_{j=m}^{N-1} 1/j - 1)/N`. -/
theorem recruitment_formula_increment (N m : ℕ) (hm : 2 ≤ m) (hmN : m < N) :
    recruitmentSuccessFormula N (m + 1) - recruitmentSuccessFormula N m =
      (recruitmentHarmonicTail N m - 1) / N := by
  rw [recruitment_formula_tail N (m + 1) (by omega), recruitment_formula_tail N m hm,
    Nat.add_sub_cancel]
  have hsplit : recruitmentHarmonicTail N (m - 1) = 1 / ((m - 1 : ℕ) : ℝ) + recruitmentHarmonicTail N m := by
    unfold recruitmentHarmonicTail
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m - 1 < N), show m - 1 + 1 = m by omega]
  rw [hsplit]
  have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m - 1 ≠ 0)
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at hm1 ⊢
  field_simp
  ring

theorem recruitment_tail_antitone (N : ℕ) {a b : ℕ} (hab : a ≤ b) :
    recruitmentHarmonicTail N b ≤ recruitmentHarmonicTail N a := by
  unfold recruitmentHarmonicTail
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
  · intro j _ _; positivity

/-- Every maximizer `M` of `g_N` over `{2,…,N}` satisfies `1/e ≤ M/N ≤ 1/e + 2/N` (`N ≥ 6`). -/
theorem recruitment_maximizer_bounds (N M : ℕ) (hN : 6 ≤ N) (hM : M ∈ Finset.Icc 2 N)
    (hmax : ∀ m ∈ Finset.Icc 2 N, recruitmentSuccessFormula N m ≤ recruitmentSuccessFormula N M) :
    (Real.exp 1)⁻¹ ≤ (M : ℝ) / N ∧ (M : ℝ) / N ≤ (Real.exp 1)⁻¹ + 2 / N := by
  simp only [Finset.mem_Icc] at hM
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlow : (Real.exp 1)⁻¹ ≤ (M : ℝ) / N := by
    rcases Nat.eq_or_lt_of_le hM.2 with h | h
    · subst h; rw [div_self hN0.ne']
      exact inv_le_one_of_one_le₀ (by have := Real.add_one_le_exp (1 : ℝ); linarith)
    · have hinc := recruitment_formula_increment N M hM.1 h
      have h1 := hmax (M + 1) (Finset.mem_Icc.mpr ⟨by omega, h⟩)
      have hT : recruitmentHarmonicTail N M ≤ 1 := by
        have : (recruitmentHarmonicTail N M - 1) / N ≤ 0 := by linarith
        have := (div_nonpos_iff.mp this)
        rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
        · linarith
        · linarith
      have hl := recruitment_tail_lower N M (by omega) hM.2
      have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
      have : (N : ℝ) / M ≤ Real.exp 1 := by
        rw [← Real.exp_log (div_pos hN0 hM0)]
        exact Real.exp_le_exp.mpr (by linarith)
      rw [inv_le_comm₀ he (div_pos hM0 hN0), inv_div]
      exact this
  refine ⟨hlow, ?_⟩
  have hM3 : 3 ≤ M := by
    by_contra h
    have hM2 : M = 2 := by omega
    rw [hM2] at hlow
    have h27 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h6 : (2 : ℝ) / N ≤ 2 / 6 := by
      gcongr; exact_mod_cast hN
    have h3 : (1 : ℝ) / 3 < (Real.exp 1)⁻¹ := by
      rw [one_div, inv_lt_inv₀ (by norm_num) he]; linarith
    push_cast at hlow
    linarith
  have hinc := recruitment_formula_increment N (M - 1) (by omega) (by omega)
  rw [show M - 1 + 1 = M by omega] at hinc
  have h1 := hmax (M - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hT : 1 ≤ recruitmentHarmonicTail N (M - 1) := by
    have : 0 ≤ (recruitmentHarmonicTail N (M - 1) - 1) / N := by linarith
    have := (div_nonneg_iff.mp this)
    rcases this with ⟨h2, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
  have hshift := recruitment_tail_upper_shift (M - 2) (N - 1) (by omega) (by omega)
  have heq : recruitmentHarmonicTail N (M - 1) = ∑ j ∈ Finset.Ico (M - 2 + 1) (N - 1 + 1), (1 : ℝ) / j := by
    unfold recruitmentHarmonicTail
    rw [show M - 2 + 1 = M - 1 by omega, show N - 1 + 1 = N by omega]
  rw [← heq] at hshift
  have hM2 : (0 : ℝ) < ((M - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 2)
  have hN1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hexp : Real.exp 1 ≤ ((N - 1 : ℕ) : ℝ) / ((M - 2 : ℕ) : ℝ) := by
    rw [← Real.exp_log (div_pos hN1 hM2)]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [le_div_iff₀ hM2] at hexp
  push_cast [Nat.cast_sub (by omega : 2 ≤ M), Nat.cast_sub (by omega : 1 ≤ N)] at hexp
  rw [div_le_iff₀ hN0]
  have : (M : ℝ) - 2 ≤ ((N : ℝ) - 1) / Real.exp 1 := by
    rw [le_div_iff₀ he]; linarith
  have h3 : ((N : ℝ) - 1) / Real.exp 1 ≤ (Real.exp 1)⁻¹ * N := by
    rw [div_eq_inv_mul]; gcongr; linarith
  have h4 : (Real.exp 1)⁻¹ * N + 2 = ((Real.exp 1)⁻¹ + 2 / N) * N := by
    field_simp
  linarith

/-- Lines 1119–1120: `g_N(⌊xN⌋) → -x log x` for every `x ∈ (0,1)`. -/
theorem source_recruitment_pointwise_asymptotic (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun N : ℕ => recruitmentSuccessFormula N ⌊x * N⌋₊) atTop
      (𝓝 (-x * Real.log x)) := by
  have hfl : Tendsto (fun N : ℕ => (⌊x * N⌋₊ : ℝ) / N) atTop (𝓝 x) :=
    (tendsto_nat_floor_mul_div_atTop hx0.le).comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hk : Tendsto (fun N : ℕ => ((⌊x * N⌋₊ - 1 : ℕ) : ℝ) / N) atTop (𝓝 x) := by
    have h := hfl.sub hinv
    rw [sub_zero] at h
    refine h.congr' ?_
    have hev : ∀ᶠ N : ℕ in atTop, 1 ≤ ⌊x * N⌋₊ := by
      have := hfl.eventually (lt_mem_nhds hx0)
      filter_upwards [this] with N hN
      by_contra h0
      push Not at h0
      have : ⌊x * N⌋₊ = 0 := by omega
      rw [this] at hN; simp at hN
    filter_upwards [hev] with N hN
    push_cast [Nat.cast_sub hN]
    ring
  have hφ : Tendsto (fun N : ℕ => Real.negMulLog (((⌊x * N⌋₊ - 1 : ℕ) : ℝ) / N)) atTop
      (𝓝 (Real.negMulLog x)) := (Real.continuous_negMulLog.tendsto x).comp hk
  have hφ' : Tendsto (fun N : ℕ => 1 / (N : ℝ) + Real.negMulLog (((⌊x * N⌋₊ - 1 : ℕ) : ℝ) / N))
      atTop (𝓝 (Real.negMulLog x)) := by simpa using hinv.add hφ
  have hev2 : ∀ᶠ N : ℕ in atTop, 2 ≤ ⌊x * N⌋₊ ∧ ⌊x * N⌋₊ ≤ N := by
    have h2 : Tendsto (fun N : ℕ => (⌊x * N⌋₊ : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop).const_mul_atTop hx0))
    filter_upwards [h2.eventually_ge_atTop 2] with N hN
    refine ⟨by exact_mod_cast hN, ?_⟩
    apply Nat.floor_le_of_le
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  rw [show -x * Real.log x = Real.negMulLog x from rfl]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hφ hφ' ?_ ?_
  · filter_upwards [hev2] with N hN
    have := (recruitment_formula_bounds N (⌊x * N⌋₊ - 1) (by omega) (by omega)).1
    rwa [show ⌊x * N⌋₊ - 1 + 1 = ⌊x * N⌋₊ by omega] at this
  · filter_upwards [hev2] with N hN
    have := (recruitment_formula_bounds N (⌊x * N⌋₊ - 1) (by omega) (by omega)).2
    rwa [show ⌊x * N⌋₊ - 1 + 1 = ⌊x * N⌋₊ by omega] at this

/-- Rejecting the first `⌊N/e⌋` candidates: `g_N(⌊N/e⌋+1) → 1/e`. -/
theorem source_recruitment_floor_strategy_limit :
    Tendsto (fun N : ℕ => recruitmentSuccessFormula N (⌊(N : ℝ) / Real.exp 1⌋₊ + 1)) atTop
      (𝓝 (Real.exp 1)⁻¹) := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he1 : 1 < Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hrw : ∀ N : ℕ, (N : ℝ) / Real.exp 1 = (Real.exp 1)⁻¹ * N := fun N => by
    rw [div_eq_inv_mul]
  simp_rw [hrw]
  have hfl : Tendsto (fun N : ℕ => (⌊(Real.exp 1)⁻¹ * N⌋₊ : ℝ) / N) atTop (𝓝 (Real.exp 1)⁻¹) :=
    (tendsto_nat_floor_mul_div_atTop (inv_nonneg.mpr he.le)).comp tendsto_natCast_atTop_atTop
  have hφ : Tendsto (fun N : ℕ => Real.negMulLog ((⌊(Real.exp 1)⁻¹ * N⌋₊ : ℝ) / N)) atTop
      (𝓝 (Real.negMulLog (Real.exp 1)⁻¹)) := (Real.continuous_negMulLog.tendsto _).comp hfl
  have hval : Real.negMulLog (Real.exp 1)⁻¹ = (Real.exp 1)⁻¹ := by
    rw [Real.negMulLog, Real.log_inv, Real.log_exp]; ring
  rw [hval] at hφ
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hφ' : Tendsto (fun N : ℕ => 1 / (N : ℝ) + Real.negMulLog ((⌊(Real.exp 1)⁻¹ * N⌋₊ : ℝ) / N))
      atTop (𝓝 (Real.exp 1)⁻¹) := by simpa using hinv.add hφ
  have hev : ∀ᶠ N : ℕ in atTop, 1 ≤ ⌊(Real.exp 1)⁻¹ * N⌋₊ ∧ ⌊(Real.exp 1)⁻¹ * N⌋₊ ≤ N := by
    have h2 : Tendsto (fun N : ℕ => (⌊(Real.exp 1)⁻¹ * N⌋₊ : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
        ((tendsto_natCast_atTop_atTop).const_mul_atTop (inv_pos.mpr he)))
    filter_upwards [h2.eventually_ge_atTop 1] with N hN
    refine ⟨by exact_mod_cast hN, Nat.floor_le_of_le ?_⟩
    have : (Real.exp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ he1.le
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hφ hφ' ?_ ?_
  · filter_upwards [hev] with N hN
    exact (recruitment_formula_bounds N _ hN.1 hN.2).1
  · filter_upwards [hev] with N hN
    exact (recruitment_formula_bounds N _ hN.1 hN.2).2

/-- Lines 1120–1123 (deterministic form): for any choice of maximizers `M_N` of `g_N` on
`{2,…,N}` (such choices exist), the maximal value tends to `1/e` and `M_N/N → 1/e`. -/
theorem source_recruitment_maximal_value_and_threshold :
    (∃ M : ℕ → ℕ, ∀ N, 2 ≤ N → M N ∈ Finset.Icc 2 N ∧
      ∀ m ∈ Finset.Icc 2 N, recruitmentSuccessFormula N m ≤ recruitmentSuccessFormula N (M N)) ∧
    ∀ M : ℕ → ℕ, (∀ N, 2 ≤ N → M N ∈ Finset.Icc 2 N ∧
      ∀ m ∈ Finset.Icc 2 N, recruitmentSuccessFormula N m ≤ recruitmentSuccessFormula N (M N)) →
      Tendsto (fun N => recruitmentSuccessFormula N (M N)) atTop (𝓝 (Real.exp 1)⁻¹) ∧
      Tendsto (fun N => (M N : ℝ) / N) atTop (𝓝 (Real.exp 1)⁻¹) := by
  classical
  refine ⟨?_, fun M hM => ⟨?_, ?_⟩⟩
  · refine ⟨fun N => if h : 2 ≤ N then (Finset.exists_max_image (Finset.Icc 2 N)
      (recruitmentSuccessFormula N) ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩).choose else 0,
      fun N hN => ?_⟩
    simp only [dite_eq_left hN]
    exact (Finset.exists_max_image (Finset.Icc 2 N)
      (recruitmentSuccessFormula N) ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩).choose_spec
  · have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / N) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hup : Tendsto (fun N : ℕ => 1 / (N : ℝ) + (Real.exp 1)⁻¹) atTop (𝓝 (Real.exp 1)⁻¹) := by
      simpa using hinv.add_const (Real.exp 1)⁻¹
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have h27 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hev : ∀ᶠ N : ℕ in atTop, 2 ≤ ⌊(N : ℝ) / Real.exp 1⌋₊ + 1 ∧
        ⌊(N : ℝ) / Real.exp 1⌋₊ + 1 ≤ N ∧ 2 ≤ N := by
      filter_upwards [eventually_ge_atTop 3] with N hN
      have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
      refine ⟨?_, ?_, by omega⟩
      · have : 1 ≤ ⌊(N : ℝ) / Real.exp 1⌋₊ := by
          apply Nat.le_floor
          rw [le_div_iff₀ he]
          have := Real.exp_one_lt_d9; push_cast; linarith
        omega
      · have : ⌊(N : ℝ) / Real.exp 1⌋₊ < N := by
          apply Nat.floor_lt' (by omega) |>.mpr
          rw [div_lt_iff₀ he]; nlinarith
        omega
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' source_recruitment_floor_strategy_limit hup ?_ ?_
    · filter_upwards [hev] with N hN
      exact (hM N hN.2.2).2 _ (Finset.mem_Icc.mpr ⟨hN.1, hN.2.1⟩)
    · filter_upwards [eventually_ge_atTop 2] with N hN
      have := (hM N hN).1
      simp only [Finset.mem_Icc] at this
      exact recruitment_formula_le N (M N) this.1 this.2
  · have hinv : Tendsto (fun N : ℕ => (2 : ℝ) / N) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_one_div_atTop_nhds_zero_nat).const_mul (2 : ℝ)
    have hup : Tendsto (fun N : ℕ => (Real.exp 1)⁻¹ + 2 / (N : ℝ)) atTop (𝓝 (Real.exp 1)⁻¹) := by
      simpa using hinv.const_add (Real.exp 1)⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 6] with N hN
      exact (recruitment_maximizer_bounds N (M N) hN (hM N (by omega)).1 (hM N (by omega)).2).1
    · filter_upwards [eventually_ge_atTop 6] with N hN
      exact (recruitment_maximizer_bounds N (M N) hN (hM N (by omega)).1 (hM N (by omega)).2).2

/-- On one original model with `N ≥ 3`: if the optimal time is the threshold rule `T_m`, then its
success probability is `g_N(m)` and `m` maximizes `g_N` on `{2,…,N}`. -/
theorem recruitment_optimal_threshold_maximizes
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (Z : Fin N → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (hl : ∀ i, HasLaw (Z i) μ P) (hi : iIndepFun Z P) (hN : 3 ≤ N) (m : ℕ) (hm : 2 ≤ m)
    (hmN : m ≤ N)
    (hT : snellFirstContactTime P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N - 1) =
      recruitmentThresholdStop Z m) :
    P.real (recruitmentSuccessEvent Z
      (snellFirstContactTime P (recruitmentRankFiltration Z hZ) (recruitmentGain Z) (N - 1))) =
      recruitmentSuccessFormula N m ∧
    ∀ m' ∈ Finset.Icc 2 N, recruitmentSuccessFormula N m' ≤ recruitmentSuccessFormula N m := by
  classical
  have hsucc : ∀ m', 2 ≤ m' → m' ≤ N →
      P.real (recruitmentSuccessEvent Z (recruitmentThresholdStop Z m')) =
        recruitmentSuccessFormula N m' := fun m' h1 h2 => by
    obtain ⟨a, b, c⟩ := source_recruitment_threshold_success P μ Z hZ hl hi m' h1 h2
    rw [a, b, c]
  obtain ⟨-, -, -, -, -, -, -, -, -, hopt⟩ := recruitment_full_source_theorem P μ Z hZ hl hi hN
  refine ⟨by rw [hT]; exact hsucc m hm hmN, fun m' hm' => ?_⟩
  simp only [Finset.mem_Icc] at hm'
  rw [← hsucc m' hm'.1 hm'.2, ← hsucc m hm hmN, ← hT]
  exact hopt _ (recruitmentThresholdStop_isStoppingTime Z hZ m') (fun ω => by
    have : recruitmentThresholdStop Z m' ω ≤ N - 1 := Nat.find_min' _ (Or.inl rfl)
    omega)

/-- Lines 1120–1126 on the original models: for any family of iid atomless-score models
indexed by the horizon `N`, the optimal success probability `ℙ(A_{T_*} = 1)` tends to `1/e`;
the thresholds `m_N` of the optimal rules satisfy `m_N/N → 1/e`; and the rule rejecting the
first `⌊N/e⌋` candidates and then taking the first record has success probability tending to
`1/e`, so its loss with respect to the optimum tends to `0` (asymptotic optimality). -/
theorem source_recruitment_model_asymptotics
    (Ω : ℕ → Type*) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
    [∀ N, IsProbabilityMeasure (P N)] (μ : ℕ → Measure ℝ) [∀ N, IsProbabilityMeasure (μ N)]
    [∀ N, NullSingletonClass (μ N)] (Z : ∀ N, Fin N → Ω N → ℝ)
    (hZ : ∀ N i, Measurable (Z N i)) (hl : ∀ N i, HasLaw (Z N i) (μ N) (P N))
    (hi : ∀ N, iIndepFun (Z N) (P N)) :
    let Tstar := fun N => snellFirstContactTime (P N) (recruitmentRankFiltration (Z N) (hZ N))
      (recruitmentGain (Z N)) (N - 1)
    Tendsto (fun N => (P N).real (recruitmentSuccessEvent (Z N) (Tstar N))) atTop
      (𝓝 (Real.exp 1)⁻¹) ∧
    (∃ m : ℕ → ℕ, ∀ N, 3 ≤ N → 2 ≤ m N ∧ m N ≤ N ∧
      Tstar N = recruitmentThresholdStop (Z N) (m N)) ∧
    (∀ m : ℕ → ℕ, (∀ N, 3 ≤ N → 2 ≤ m N ∧ m N ≤ N ∧
      Tstar N = recruitmentThresholdStop (Z N) (m N)) →
      Tendsto (fun N => (m N : ℝ) / N) atTop (𝓝 (Real.exp 1)⁻¹)) ∧
    Tendsto (fun N => (P N).real (recruitmentSuccessEvent (Z N)
      (recruitmentThresholdStop (Z N) (⌊(N : ℝ) / Real.exp 1⌋₊ + 1)))) atTop
      (𝓝 (Real.exp 1)⁻¹) ∧
    Tendsto (fun N => (P N).real (recruitmentSuccessEvent (Z N) (Tstar N)) -
      (P N).real (recruitmentSuccessEvent (Z N)
        (recruitmentThresholdStop (Z N) (⌊(N : ℝ) / Real.exp 1⌋₊ + 1)))) atTop (𝓝 0) := by
  classical
  intro Tstar
  have hex : ∃ m : ℕ → ℕ, ∀ N, 3 ≤ N → 2 ≤ m N ∧ m N ≤ N ∧
      Tstar N = recruitmentThresholdStop (Z N) (m N) := by
    refine ⟨fun N => if h : 3 ≤ N then
      (recruitment_full_source_theorem (P N) (μ N) (Z N) (hZ N) (hl N) (hi N) h).2.choose
      else 0, fun N hN => ?_⟩
    simp only [dite_eq_left hN]
    obtain ⟨h1, h2, h3, -⟩ :=
      (recruitment_full_source_theorem (P N) (μ N) (Z N) (hZ N) (hl N) (hi N) hN).2.choose_spec
    exact ⟨h1, h2, h3⟩
  obtain ⟨M0, hM0⟩ := source_recruitment_maximal_value_and_threshold.1
  have hmax : ∀ m : ℕ → ℕ, (∀ N, 3 ≤ N → 2 ≤ m N ∧ m N ≤ N ∧
      Tstar N = recruitmentThresholdStop (Z N) (m N)) →
      (∀ N, 2 ≤ N → (fun N => if 3 ≤ N then m N else M0 N) N ∈ Finset.Icc 2 N ∧
        ∀ m' ∈ Finset.Icc 2 N, recruitmentSuccessFormula N m' ≤
          recruitmentSuccessFormula N ((fun N => if 3 ≤ N then m N else M0 N) N)) ∧
      ∀ N, 3 ≤ N → (P N).real (recruitmentSuccessEvent (Z N) (Tstar N)) =
        recruitmentSuccessFormula N (m N) := by
    intro m hm
    refine ⟨fun N hN => ?_, fun N hN => ?_⟩
    · by_cases h3 : 3 ≤ N
      · simp only [ite_eq_left h3]
        obtain ⟨h1, h2, h4⟩ := hm N h3
        exact ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, (recruitment_optimal_threshold_maximizes (P N) (μ N)
          (Z N) (hZ N) (hl N) (hi N) h3 (m N) h1 h2 h4).2⟩
      · simp only [ite_eq_right h3]; exact hM0 N hN
    · obtain ⟨h1, h2, h4⟩ := hm N hN
      exact (recruitment_optimal_threshold_maximizes (P N) (μ N) (Z N) (hZ N) (hl N) (hi N) hN
        (m N) h1 h2 h4).1
  obtain ⟨m, hm⟩ := hex
  have hval : Tendsto (fun N => (P N).real (recruitmentSuccessEvent (Z N) (Tstar N))) atTop
      (𝓝 (Real.exp 1)⁻¹) := by
    obtain ⟨hM, hP⟩ := hmax m hm
    refine ((source_recruitment_maximal_value_and_threshold.2 _ hM).1).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    simp only [ite_eq_left hN]; exact (hP N hN).symm
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hfloor : Tendsto (fun N => (P N).real (recruitmentSuccessEvent (Z N)
      (recruitmentThresholdStop (Z N) (⌊(N : ℝ) / Real.exp 1⌋₊ + 1)))) atTop
      (𝓝 (Real.exp 1)⁻¹) := by
    refine source_recruitment_floor_strategy_limit.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : 1 ≤ ⌊(N : ℝ) / Real.exp 1⌋₊ := by
      apply Nat.le_floor
      rw [le_div_iff₀ he]
      have := Real.exp_one_lt_d9; push_cast; linarith
    have h2 : ⌊(N : ℝ) / Real.exp 1⌋₊ < N := by
      apply Nat.floor_lt' (by omega) |>.mpr
      have := Real.add_one_le_exp (1 : ℝ)
      rw [div_lt_iff₀ he]; nlinarith
    obtain ⟨a, b, c⟩ := source_recruitment_threshold_success (P N) (μ N) (Z N) (hZ N) (hl N)
      (hi N) (⌊(N : ℝ) / Real.exp 1⌋₊ + 1) (by omega) (by omega)
    rw [a, b, c]
  refine ⟨hval, ⟨m, hm⟩, fun m' hm' => ?_, hfloor, by simpa using hval.sub hfloor⟩
  obtain ⟨hM, -⟩ := hmax m' hm'
  refine ((source_recruitment_maximal_value_and_threshold.2 _ hM).2).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  simp only [ite_eq_left hN]

/-- The numerical value quoted on line 1122: `1/e ≈ 0.3679` (to within `10⁻⁴`). -/
theorem recruitment_inv_exp_approx : |(Real.exp 1)⁻¹ - 0.3679| < 0.0001 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_inv_comm₀ (by norm_num) he]; norm_num; linarith
  · rw [sub_lt_iff_lt_add, inv_lt_comm₀ he (by norm_num)]; norm_num; linarith

end ProSto.Martingales
