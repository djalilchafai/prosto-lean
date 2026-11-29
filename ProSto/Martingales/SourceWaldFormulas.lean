import ProSto.Martingales.WaldSourceTheorem
import ProSto.Martingales.WaldStoppedBracket
import ProSto.Martingales.WaldStoppedBracketMCT
import ProSto.Martingales.DoobStoppingSourceProcess
import ProSto.Martingales.SourceIndependentSumMartingale
import ProSto.Martingales.SourceGamblerRuinStoppedMoments
import ProSto.Martingales.SourceGamblerRuinExitTime
import ProSto.Martingales.SourceGamblerRuinWalk

/-!
# Wald's formulas (`th:wald`) and their proof

Source: `ch-martingales.tex`, skippable block lines 1674–1713: theorem
`wald`, the example of centered random walks with the gambler's ruin, and the
proof. `⟨M⟩` is the predictable (oblique) bracket `obliqueBracket`, the
stopping time takes values in `WithTop ℕ` and is only assumed finite almost
surely; `M_T`, `⟨M⟩_T` are the stopped values.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- Source lines 1677–1685: for a square-integrable martingale and an a.s.
finite stopping time with `⟨M⟩_T ∈ L¹`: `M_T ∈ L²`, `E(M_T) = E(M_0)`,
`E(M_T²) = E(M_0²) + E(⟨M⟩_T)`, and `Var(M_T) = Var(M_0) + E(⟨M⟩_T)`. -/
theorem source_wald_formulas
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime ℱ T) (hTfin : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hBracket : Integrable (stoppedValue (obliqueBracket ℱ μ M) T) μ) :
    MemLp (stoppedValue M T) 2 μ ∧
    (∫ ω, stoppedValue M T ω ∂μ) = (∫ ω, M 0 ω ∂μ) ∧
    (∫ ω, stoppedValue M T ω ^ 2 ∂μ) = (∫ ω, M 0 ω ^ 2 ∂μ) +
      (∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ) ∧
    variance (stoppedValue M T) μ =
      variance (M 0) μ + (∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ) :=
  wald_source ℱ M hM hL2 hT hTfin hBracket

/-- Census target `stopped-bracket-identity` (source line 1706):
`⟨M^T⟩ = ⟨M⟩^T`, via the stopped conditional increment identity
`Δ⟨M^T⟩_{k+1} = 1_{T>k} Δ⟨M⟩_{k+1}` (predictable indicator pulled out). -/
theorem source_wald_stopped_bracket
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ} (hT : IsStoppingTime ℱ T) :
    (∀ k, obliqueBracketIncrement ℱ μ (stoppedProcess M T) k =ᵐ[μ]
      {ω | (k : WithTop ℕ) < T ω}.indicator (obliqueBracketIncrement ℱ μ M k)) ∧
    ∀ n, obliqueBracket ℱ μ (stoppedProcess M T) n =ᵐ[μ]
      stoppedProcess (obliqueBracket ℱ μ M) T n :=
  ⟨wald_stopped_bracket_increment ℱ M hL2 hT, wald_stopped_bracket ℱ M hL2 hT⟩

/-- Source lines 1701–1712 (the proof): `(M_{n∧T})` is a martingale with
`E(M_{n∧T}) = E(M_0)`; Doob's decomposition of `M_{n∧T}²` (with
`⟨M^T⟩ = ⟨M⟩^T`) gives `E(M_{n∧T}²) = E(M_0²) + E(⟨M⟩_{n∧T})`; monotone
convergence gives `E(⟨M⟩_{n∧T}) → E(⟨M⟩_T)`; `M_{n∧T} → M_T` in `L²` and
in `L¹`. -/
theorem source_wald_proof_steps
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime ℱ T) (hTfin : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hBracket : Integrable (stoppedValue (obliqueBracket ℱ μ M) T) μ) :
    Martingale (stoppedProcess M T) ℱ μ ∧
    (∀ n, ∫ ω, stoppedProcess M T n ω ∂μ = ∫ ω, M 0 ω ∂μ) ∧
    (∀ n, (∫ ω, stoppedProcess M T n ω ^ 2 ∂μ) =
      (∫ ω, M 0 ω ^ 2 ∂μ) + ∫ ω, stoppedProcess (obliqueBracket ℱ μ M) T n ω ∂μ) ∧
    (∀ n, obliqueBracket ℱ μ (stoppedProcess M T) n =ᵐ[μ]
      stoppedProcess (obliqueBracket ℱ μ M) T n) ∧
    Tendsto (fun n => ∫ ω, stoppedProcess (obliqueBracket ℱ μ M) T n ω ∂μ)
      atTop (𝓝 (∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ)) ∧
    Tendsto (fun n => eLpNorm (stoppedProcess M T n - stoppedValue M T) 2 μ) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (stoppedProcess M T n - stoppedValue M T) 1 μ) atTop (𝓝 0) := by
  have hMT := (doobStopping_source_stopped_process μ ℱ M T hT).1 hM
  obtain ⟨-, h2, h1, -⟩ := wald_source_convergence_and_formulas ℱ M hM hL2 hT hTfin hBracket
  refine ⟨hMT, fun n => ?_, wald_stopped_second_moment ℱ M hM hL2 hT,
    wald_stopped_bracket ℱ M hL2 hT, wald_stopped_bracket_mct ℱ M hL2 hT hTfin hBracket, h2, h1⟩
  have h := hMT.setIntegral_eq (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  rw [← h]
  exact integral_congr_ae (ae_of_all _ fun ω => stoppedProcess_eq_of_le (by simp))

/-- Source lines 1696–1698: for `M_n = S_n - n m`, `S_n = Z_1 + ⋯ + Z_n`
with independent square-integrable `Z_k` of common mean `m` and variance
`σ²` (identical distribution is not needed), `M` is a martingale for the
natural filtration of `S` and `⟨M⟩_n = σ² n` almost surely. -/
theorem source_walk_bracket
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (h2 : ∀ n, MemLp (Z n) 2 P) (m σ : ℝ) (hmean : ∀ n, ∫ ω, Z n ω ∂P = m)
    (hvar : ∀ n, variance (Z n) P = σ ^ 2) :
    let S := simpleWalkPath Z
    let M := fun n ω => S n ω - (n : ℝ) * m
    let F := Filtration.natural S (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable)
    Martingale M F P ∧ (∀ n, MemLp (M n) 2 P) ∧
      ∀ n, obliqueBracket F P M n =ᵐ[P] fun _ => σ ^ 2 * n := by
  intro S M F
  have hI : ∀ n, Integrable (Z n) P := fun n => (h2 n).integrable one_le_two
  obtain ⟨-, -, -, -, -, -, hmart, -, -⟩ := source_independent_sum_martingale P Z hm hi hI 0 m hmean
  have hF : Filtration.natural (fun n ω => simpleWalkPath Z n ω + 0)
      (fun n => ((simpleWalkPath_measurable Z hm n).add measurable_const).stronglyMeasurable) = F :=
    source_natural_deterministic_shift (simpleWalkPath Z) (simpleWalkPath_measurable Z hm)
      (fun _ => 0)
  have hMeq : (fun n ω => simpleWalkPath Z n ω + 0 - (n : ℝ) * m) = M := by
    funext n ω; simp [M, S]
  have hMart : Martingale M F P := by rw [← hF, ← hMeq]; exact hmart
  have hML2 : ∀ n, MemLp (M n) 2 P := fun n => by
    have : M n = (∑ k ∈ Finset.range n, Z k) - fun _ => (n : ℝ) * m := by
      funext ω; simp [M, S, simpleWalkPath]
    rw [this]; exact (memLp_finsetSum' _ fun k _ => h2 k).sub (memLp_const _)
  have hinc : ∀ k ω, M (k + 1) ω - M k ω = Z k ω - m := fun k ω => by
    simp only [M, S, simpleWalkPath, Finset.sum_range_succ]; push_cast; ring
  have hFinc : F = simpleWalkIncrementFiltration Z hm :=
    simpleWalk_naturalFiltration_eq_incrementFiltration Z hm
  have hstep : ∀ k, obliqueBracketIncrement F P M k =ᵐ[P] fun _ => σ ^ 2 := fun k => by
    have hfun : (fun ω => (M (k + 1) ω - M k ω) ^ 2) = fun ω => (Z k ω - m) ^ 2 := by
      funext ω; rw [hinc]
    have hv := hvar k
    rw [variance_eq_integral (hm k).aemeasurable, hmean] at hv
    rw [obliqueBracketIncrement, hfun, hFinc]
    have h := simpleWalkIncrement_independent_past P Z hm hi k
    rw [← BorelSpace.measurable_eq] at h
    rw [← hv]
    exact condExp_indep_eq (hm k).comap_le (Filtration.le _ _)
      (((measurable_id.sub measurable_const).pow_const 2).comp
        (comap_measurable (Z k))).stronglyMeasurable h
  refine ⟨hMart, hML2, fun n => ?_⟩
  filter_upwards [ae_all_iff.mpr hstep] with ω hω
  simp only [obliqueBracket, Finset.sum_apply, hω, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

/-- Source line 1699: the use for the gambler's ruin (`xp:ruine`). For the
walk with independent `±1` steps of probability `p ∈ (0,1]` for `+1`, exiting
`(-a, b)` at time `T`, Wald's formulas applied to `M_n = S_n - n(2p-1)` with
`⟨M⟩_n = 4p(1-p) n` give `E(S_T) = (2p-1) E(T)` and
`E((S_T - (2p-1)T)²) = 4p(1-p) E(T)`; in the fair case `E(S_T) = 0` and
`E(S_T²) = E(T)`. -/
theorem source_wald_gambler_ruin
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (Z n)) (hi : iIndepFun Z P)
    (p : unitInterval) (hp : 0 < (p : ℝ))
    (hl : ∀ k, HasLaw (Z k) (bernoulliMeasure 1 (-1) p) P)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    let S := simpleWalkPath Z
    let T := hittingAfter S {-(a : ℝ), (b : ℝ)} 1
    let L := fun ω => (((T ω).untopD 0 : ℕ) : ℝ)
    let d := 2 * (p : ℝ) - 1
    let v := 4 * (p : ℝ) * (1 - p)
    (∫ ω, stoppedValue S T ω ∂P) = d * ∫ ω, L ω ∂P ∧
    (∫ ω, (stoppedValue S T ω - d * L ω) ^ 2 ∂P) = v * ∫ ω, L ω ∂P ∧
    ((p : ℝ) = 1 / 2 → (∫ ω, stoppedValue S T ω ∂P) = 0 ∧
      (∫ ω, stoppedValue S T ω ^ 2 ∂P) = ∫ ω, L ω ∂P) := by
  intro S T L d v
  let F := Filtration.natural S (fun n => (simpleWalkPath_measurable Z hm n).stronglyMeasurable)
  have hT : IsStoppingTime F T := (source_ruin_walk_and_barriers Z hm a b ha hb).2.2.2.2.2.1
  have geo := source_ruin_geometric_exit_time P Z hm hi p hp hl a b ha hb
  have hLI : Integrable L P := geo.2.2.1.integrable one_le_two
  have hfin : ∀ᵐ ω ∂P, T ω ≠ ⊤ := geo.2.1.mono fun _ h => h.2.1
  obtain ⟨-, -, hstakes⟩ := source_ruin_signed_stakes P Z hm hi p hl
  have h2 : ∀ k, MemLp (Z k) 2 P := fun k => (hstakes k).2.2.1
  have hmean : ∀ k, ∫ ω, Z k ω ∂P = d := fun k => (hstakes k).2.2.2.1
  have hvar : ∀ k, variance (Z k) P = (2 * Real.sqrt ((p : ℝ) * (1 - p))) ^ 2 := fun k => by
    rw [(hstakes k).2.2.2.2, mul_pow, Real.sq_sqrt (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2))]
    ring
  obtain ⟨hMart, hML2, hBr⟩ := source_walk_bracket P Z hm hi h2 d _ hmean hvar
  set σ := 2 * Real.sqrt ((p : ℝ) * (1 - p))
  have hσ : σ ^ 2 = v := by
    simp only [σ, v, mul_pow, Real.sq_sqrt (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2))]; ring
  let M := fun n ω => S n ω - (n : ℝ) * d
  have hBrT : stoppedValue (obliqueBracket F P M) T =ᵐ[P] fun ω => v * L ω := by
    filter_upwards [ae_all_iff.mpr hBr, hfin] with ω hω hTω
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hTω
    simp only [stoppedValue, ← hk, WithTop.untopD_coe, L]
    refine (hω k).trans ?_
    show σ ^ 2 * (k : ℝ) = v * k
    rw [hσ]
  have hBrInt : Integrable (stoppedValue (obliqueBracket F P M) T) P :=
    (hLI.const_mul v).congr hBrT.symm
  obtain ⟨hMem, hE1, hE2, -⟩ := wald_source F M hMart hML2 hT hfin hBrInt
  have hMT : stoppedValue M T =ᵐ[P] fun ω => stoppedValue S T ω - d * L ω := by
    filter_upwards [hfin] with ω hTω
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hTω
    simp only [stoppedValue, M, ← hk, WithTop.untopD_coe, L]
    ring
  have hM0 : ∀ ω, M 0 ω = 0 := fun ω => by simp [M, S, simpleWalkPath]
  have hMTint : Integrable (stoppedValue M T) P := hMem.integrable one_le_two
  have hSTint : Integrable (stoppedValue S T) P :=
    (hMTint.add (hLI.const_mul d)).congr (hMT.mono fun ω h => by
      simp only [Pi.add_apply, h]; ring)
  have hE1' : (∫ ω, stoppedValue S T ω ∂P) = d * ∫ ω, L ω ∂P := by
    have h0 : (∫ ω, stoppedValue S T ω - d * L ω ∂P) = 0 := by
      rw [← integral_congr_ae hMT, hE1]; simp [hM0]
    rw [integral_sub hSTint (hLI.const_mul d), integral_const_mul] at h0
    linarith
  have hE2' : (∫ ω, (stoppedValue S T ω - d * L ω) ^ 2 ∂P) = v * ∫ ω, L ω ∂P := by
    have hsq : (fun ω => stoppedValue M T ω ^ 2) =ᵐ[P]
        fun ω => (stoppedValue S T ω - d * L ω) ^ 2 := hMT.mono fun ω h => by simp only [h]
    rw [← integral_congr_ae hsq, hE2, integral_congr_ae hBrT, integral_const_mul]
    simp [hM0]
  refine ⟨hE1', hE2', fun hfair => ?_⟩
  have hd : d = 0 := by simp only [d, hfair]; norm_num
  have hv : v = 1 := by simp only [v, hfair]; norm_num
  refine ⟨by rw [hE1', hd, zero_mul], ?_⟩
  simpa [hd, hv] using hE2'

end ProSto.Martingales
