import ProSto.Martingales.L2BoundedSourceTheorem
import ProSto.Martingales.L2MartingaleHilbertBridge
import ProSto.Martingales.L2MartingaleIncrementVariance
import ProSto.Martingales.L2MartingaleTailEnergyControl
import ProSto.Martingales.L2MartingaleBoundedMomentsBridge
import ProSto.Martingales.L2BoundedSourceConvergence
import ProSto.Martingales.L2MartingaleDoobMaxReindex
import ProSto.Martingales.L2MartingaleDoobTail
import ProSto.Martingales.L2MartingaleShiftedSubmartingale

/-!
# Proof of the theorem `martborL2`

Source: `ch-martingales.tex`, proof of theorem `martborL2`, lines 1621–1672.
`ΔM_k = M_k - M_{k-1}`. Square-integrability of the coordinates is either
assumed explicitly (for identities valid for every square-integrable
martingale) or derived from the source hypothesis `sup_n E(M_n²) < ∞`
(stated in `[0,∞]`). The oscillation `X_n = sup_{i,j≥n} |M_i - M_j|` and the
tail deviation `Y_n = sup_{k≥n} |M_k - M_n|` are taken in `[0,∞]`, so they
are defined on every path; their moments are extended lower integrals.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- Source lines 1623–1629: for `n ≥ 1` and `1 ≤ k < n`,
`E(ΔM_k ΔM_n) = E(E(ΔM_k ΔM_n | 𝓕_{n-1})) = E(ΔM_k E(ΔM_n | 𝓕_{n-1})) = 0`. -/
theorem source_l2_increment_orthogonality_chain
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ j, MemLp (M j) 2 μ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (∫ ω, (M k ω - M (k - 1) ω) * (M n ω - M (n - 1) ω) ∂μ) =
        ∫ ω, μ[(fun ω => (M k ω - M (k - 1) ω) * (M n ω - M (n - 1) ω)) | ℱ (n - 1)] ω ∂μ ∧
    (∫ ω, μ[(fun ω => (M k ω - M (k - 1) ω) * (M n ω - M (n - 1) ω)) | ℱ (n - 1)] ω ∂μ) =
        ∫ ω, (M k ω - M (k - 1) ω) * μ[(fun ω => M n ω - M (n - 1) ω) | ℱ (n - 1)] ω ∂μ ∧
    (∫ ω, (M k ω - M (k - 1) ω) * μ[(fun ω => M n ω - M (n - 1) ω) | ℱ (n - 1)] ω ∂μ) = 0 := by
  have _ := hk
  let A : Ω → ℝ := fun ω => M k ω - M (k - 1) ω
  let B : Ω → ℝ := fun ω => M n ω - M (n - 1) ω
  have hA2 : MemLp A 2 μ := (hL2 k).sub (hL2 (k - 1))
  have hB2 : MemLp B 2 μ := (hL2 n).sub (hL2 (n - 1))
  have hAB : Integrable (A * B) μ := hA2.integrable_mul hB2
  have hBint : Integrable B μ := hB2.integrable one_le_two
  have hAmeas : StronglyMeasurable[ℱ (n - 1)] A :=
    ((hM.stronglyAdapted k).mono (ℱ.mono (by omega))).sub
      ((hM.stronglyAdapted (k - 1)).mono (ℱ.mono (by omega)))
  have hpull : μ[A * B | ℱ (n - 1)] =ᵐ[μ] A * μ[B | ℱ (n - 1)] :=
    condExp_mul_of_stronglyMeasurable_left hAmeas hAB hBint
  have hzero : μ[B | ℱ (n - 1)] =ᵐ[μ] 0 := by
    have hsub := condExp_sub (hM.integrable n) (hM.integrable (n - 1)) (ℱ (n - 1)) (μ := μ)
    have h1 := hM.condExp_ae_eq (show n - 1 ≤ n by omega)
    have h2 : μ[M (n - 1) | ℱ (n - 1)] = M (n - 1) :=
      condExp_of_stronglyMeasurable (ℱ.le _) (hM.stronglyAdapted (n - 1)) (hM.integrable _)
    filter_upwards [hsub, h1] with ω hs h1'
    change μ[M n - M (n - 1) | ℱ (n - 1)] ω = 0
    rw [hs, Pi.sub_apply, h1', h2, sub_self]
  refine ⟨(integral_condExp (ℱ.le (n - 1))).symm, integral_congr_ae hpull, ?_⟩
  rw [integral_congr_ae (hzero.mono fun ω h => by
    show A ω * μ[B | ℱ (n - 1)] ω = (0 : Ω → ℝ) ω; rw [h]; simp)]
  simp

private theorem increment_energy_eq_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hL2 : ∀ n, MemLp (M n) 2 μ) (k : ℕ) :
    martingaleIncrementEnergy (martingaleL2Class M hL2) k = ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ := by
  rw [martingaleIncrementEnergy, real_inner_self_eq_norm_sq,
    martingaleL2Class_sub_norm_sq_eq_integral_sq]

/-- Source lines 1630–1635 (and census target `L2-increments-Pythagoras`):
distinct increments are orthogonal, and for all `n, m`,
`E((M_{n+m} - M_n)²) = ∑_{k=n+1}^{n+m} E((ΔM_k)²)`. -/
theorem source_l2_increment_pythagoras
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ j, MemLp (M j) 2 μ) :
    (∀ k n : ℕ, 1 ≤ k → 1 ≤ n → k ≠ n →
      ∫ ω, (M k ω - M (k - 1) ω) * (M n ω - M (n - 1) ω) ∂μ = 0) ∧
    ∀ n m : ℕ, (∫ ω, (M (n + m) ω - M n ω) ^ 2 ∂μ) =
      ∑ k ∈ Finset.Icc (n + 1) (n + m), ∫ ω, (M k ω - M (k - 1) ω) ^ 2 ∂μ := by
  refine ⟨fun k n hk hn hkn => ?_, fun n m => ?_⟩
  · rcases lt_or_gt_of_ne hkn with h | h
    · obtain ⟨h1, h2, h3⟩ := source_l2_increment_orthogonality_chain ℱ M hM hL2 hk h
      rw [h1, h2, h3]
    · obtain ⟨h1, h2, h3⟩ := source_l2_increment_orthogonality_chain ℱ M hM hL2 hn h
      have := (h1.trans h2).trans h3
      rw [← this]; exact integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
  · have h := martingaleL2_tailVariance ℱ M hM hL2 n m
    rw [real_inner_self_eq_norm_sq, martingaleL2Class_sub_norm_sq_eq_integral_sq] at h
    simp only [increment_energy_eq_integral] at h
    rw [h, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by congr 1; omega) fun i _ => ?_
    simp only [show n + 1 + i = n + i + 1 by omega, Nat.add_sub_cancel]

/-- Source lines 1636–1641: from `sup_n E(M_n²) < ∞` one gets
`sup_n E((M_n - M_0)²) < ∞`, hence (by the previous identity with `n = 0`)
`∑_{k≥1} E((ΔM_k)²) < ∞`; the series is written with `k+1 ≥ 1`. -/
theorem source_l2_increment_energy_summable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) < ∞) :
    (⨆ n, ∫⁻ ω, ENNReal.ofReal ((M n ω - M 0 ω) ^ 2) ∂μ) < ∞ ∧
    (∑' k, ENNReal.ofReal (∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ)) < ∞ ∧
    Summable (fun k => ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ) := by
  obtain ⟨hL2, -⟩ := l2Source_coordinates_and_bound_of_moment_sup ℱ M hM hBound
  set S := ⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ
  have hpt : ∀ n ω, ENNReal.ofReal ((M n ω - M 0 ω) ^ 2) ≤
      2 * ENNReal.ofReal (M n ω ^ 2) + 2 * ENNReal.ofReal (M 0 ω ^ 2) := fun n ω => by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (M n ω + M 0 ω)])
  have hsup : (⨆ n, ∫⁻ ω, ENNReal.ofReal ((M n ω - M 0 ω) ^ 2) ∂μ) ≤ 2 * S + 2 * S := by
    refine iSup_le fun n => ?_
    calc (∫⁻ ω, ENNReal.ofReal ((M n ω - M 0 ω) ^ 2) ∂μ)
        ≤ ∫⁻ ω, (2 * ENNReal.ofReal (M n ω ^ 2) + 2 * ENNReal.ofReal (M 0 ω ^ 2)) ∂μ :=
          lintegral_mono (hpt n)
      _ ≤ 2 * (∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) +
          2 * ∫⁻ ω, ENNReal.ofReal (M 0 ω ^ 2) ∂μ := by
          rw [lintegral_add_left'
            (((hL2 n).aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal.const_mul 2),
            lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
      _ ≤ 2 * S + 2 * S := add_le_add (mul_le_mul_right (le_iSup (fun n =>
          ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) n) 2) (mul_le_mul_right (le_iSup (fun n =>
          ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) 0) 2)
  have hfin : (⨆ n, ∫⁻ ω, ENNReal.ofReal ((M n ω - M 0 ω) ^ 2) ∂μ) < ∞ :=
    hsup.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hBound,
        ENNReal.mul_lt_top (by simp) hBound⟩)
  have hpyth := (source_l2_increment_pythagoras ℱ M hM hL2).2 0
  have hint : ∀ n, Integrable (fun ω => (M n ω - M 0 ω) ^ 2) μ := fun n =>
    ((hL2 n).sub (hL2 0)).integrable_sq
  have hpartial : ∀ m, (∑ k ∈ Finset.range m, ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ) =
      ∫ ω, (M m ω - M 0 ω) ^ 2 ∂μ := fun m => by
    rw [show (fun ω => (M m ω - M 0 ω) ^ 2) = fun ω => (M (0 + m) ω - M 0 ω) ^ 2 by simp,
      hpyth m, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by simp) fun i _ => ?_
    simp only [show 0 + 1 + i = i + 1 by omega, Nat.add_sub_cancel]
  have hle : ∀ m, ENNReal.ofReal (∫ ω, (M m ω - M 0 ω) ^ 2 ∂μ) ≤
      ⨆ n, ∫⁻ ω, ENNReal.ofReal ((M n ω - M 0 ω) ^ 2) ∂μ := fun m => by
    rw [ofReal_integral_eq_lintegral_ofReal (hint m) (ae_of_all _ fun ω => sq_nonneg _)]
    exact le_iSup (fun n => ∫⁻ ω, ENNReal.ofReal ((M n ω - M 0 ω) ^ 2) ∂μ) m
  have hnn : ∀ k, 0 ≤ ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ := fun k =>
    integral_nonneg fun ω => sq_nonneg _
  have htsum : (∑' k, ENNReal.ofReal (∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ)) ≤
      ⨆ n, ∫⁻ ω, ENNReal.ofReal ((M n ω - M 0 ω) ^ 2) ∂μ := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun m => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k, hpartial]
    exact hle m
  refine ⟨hfin, htsum.trans_lt hfin, ?_⟩
  refine summable_of_sum_range_le hnn (c := (⨆ n, ∫⁻ ω,
    ENNReal.ofReal ((M n ω - M 0 ω) ^ 2) ∂μ).toReal) fun m => ?_
  rw [hpartial, ← ENNReal.ofReal_le_iff_le_toReal hfin.ne]
  exact hle m

/-- Source lines 1642–1645: the martingale is Cauchy in `L²`, hence converges
in `L²` to some `M_∞ ∈ L²`; and almost-sure convergence follows from the
almost-sure Cauchy property (completeness of `ℝ`). -/
theorem source_l2_cauchy_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) < ∞) :
    ∃ hL2 : ∀ n, MemLp (M n) 2 μ, CauchySeq (martingaleL2Class M hL2) ∧
      (∃ Mlim : Lp ℝ 2 μ, Tendsto (martingaleL2Class M hL2) atTop (𝓝 Mlim)) ∧
      ∀ ω, CauchySeq (fun n => M n ω) → ∃ l, Tendsto (fun n => M n ω) atTop (𝓝 l) := by
  obtain ⟨hL2, -⟩ := l2Source_coordinates_and_bound_of_moment_sup ℱ M hM hBound
  have hsum := (source_l2_increment_energy_summable ℱ M hM hBound).2.2
  have hE : martingaleIncrementEnergy (martingaleL2Class M hL2) =
      fun k => ∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ := funext (increment_energy_eq_integral M hL2)
  have hC : CauchySeq (martingaleL2Class M hL2) :=
    cauchySeq_of_summable_increment_variances _ (martingaleIncrementEnergy (martingaleL2Class M hL2))
      (fun k => real_inner_self_nonneg) (hE ▸ hsum) (martingaleL2_tailVariance ℱ M hM hL2)
  exact ⟨hL2, hC, cauchySeq_tendsto_of_complete hC, fun ω h => cauchySeq_tendsto_of_complete h⟩

/-- The source oscillation `X_n = sup_{i,j ≥ n} |M_i - M_j|` (line 1647). -/
noncomputable def sourceL2Oscillation {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ i, ⨆ j, if n ≤ i ∧ n ≤ j then ENNReal.ofReal |M i ω - M j ω| else 0

/-- The source tail deviation `Y_n = sup_{k ≥ n} |M_k - M_n|` (line 1659). -/
noncomputable def sourceL2TailDeviation {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ k, if n ≤ k then ENNReal.ofReal |M k ω - M n ω| else 0

private theorem oscillation_le_iff {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (c : ℝ≥0∞) :
    sourceL2Oscillation M n ω ≤ c ↔ ∀ i j, n ≤ i → n ≤ j → ENNReal.ofReal |M i ω - M j ω| ≤ c := by
  simp only [sourceL2Oscillation, iSup_le_iff]
  refine forall₂_congr fun i j => ⟨fun h hi hj => by simpa [hi, hj] using h, fun h => ?_⟩
  split_ifs with hij
  · exact h hij.1 hij.2
  · exact bot_le

private theorem oscillation_antitone {Ω : Type*} (M : ℕ → Ω → ℝ) (ω : Ω) :
    Antitone (fun n => sourceL2Oscillation M n ω) := by
  intro n m hnm
  rw [oscillation_le_iff]
  intro i j hi hj
  exact le_iSup_of_le i <| le_iSup_of_le j <| by
    simp [show n ≤ i from hnm.trans hi, show n ≤ j from hnm.trans hj]

private theorem oscillation_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (M : ℕ → Ω → ℝ) (hM : ∀ n, Measurable (M n)) (n : ℕ) :
    Measurable (sourceL2Oscillation M n) := by
  refine Measurable.iSup fun i => Measurable.iSup fun j => ?_
  by_cases h : n ≤ i ∧ n ≤ j
  · simp only [h, and_self, ↓reduceIte]
    exact ENNReal.measurable_ofReal.comp ((hM i).sub (hM j)).abs
  · simp [h]

/-- Source lines 1645–1650: `0 ≤ X_n` decreases to `X_∞ = inf_n X_n`, and the
path `(M_n(ω))` is Cauchy iff `X_n(ω) → 0`. -/
theorem source_l2_oscillation_basic {Ω : Type*} (M : ℕ → Ω → ℝ) (ω : Ω) :
    Antitone (fun n => sourceL2Oscillation M n ω) ∧
    Tendsto (fun n => sourceL2Oscillation M n ω) atTop (𝓝 (⨅ n, sourceL2Oscillation M n ω)) ∧
    (CauchySeq (fun n => M n ω) ↔ Tendsto (fun n => sourceL2Oscillation M n ω) atTop (𝓝 0)) := by
  have hA := oscillation_antitone M ω
  refine ⟨hA, tendsto_atTop_iInf hA, ⟨fun hC => ?_, fun hT => ?_⟩⟩
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    rcases eq_or_ne ε ∞ with htop | htop
    · exact Eventually.of_forall fun _ => htop ▸ le_top
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hC ε.toReal (ENNReal.toReal_pos hε.ne' htop)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [oscillation_le_iff]
    intro i j hi hj
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (by
      have := hN i (hn.trans hi) j (hn.trans hj)
      rw [Real.dist_eq] at this; exact this.le)
  · rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hT.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
    refine ⟨N, fun i hi j hj => ?_⟩
    have h1 : ENNReal.ofReal |M i ω - M j ω| ≤ sourceL2Oscillation M N ω :=
      (oscillation_le_iff M N ω _).mp le_rfl i j hi hj
    rw [Real.dist_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (h1.trans_lt (hN N le_rfl))

/-- Source lines 1651–1655: it suffices that `E(X_∞²) = 0` (squares chosen
for convenience), and by Fatou it suffices that `E(X_n²) → 0`. -/
theorem source_l2_oscillation_reduction
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (M : ℕ → Ω → ℝ) (hM : ∀ n, Measurable (M n)) :
    (Tendsto (fun n => ∫⁻ ω, sourceL2Oscillation M n ω ^ 2 ∂μ) atTop (𝓝 0) →
      ∫⁻ ω, (⨅ n, sourceL2Oscillation M n ω) ^ 2 ∂μ = 0) ∧
    ((∫⁻ ω, (⨅ n, sourceL2Oscillation M n ω) ^ 2 ∂μ) = 0 →
      ∀ᵐ ω ∂μ, CauchySeq (fun n => M n ω)) := by
  have hmeas : ∀ n, Measurable (fun ω => sourceL2Oscillation M n ω ^ 2) :=
    fun n => (oscillation_measurable M hM n).pow_const 2
  have hinf : ∀ ω, (⨅ n, sourceL2Oscillation M n ω) ^ 2 =
      liminf (fun n => sourceL2Oscillation M n ω ^ 2) atTop := fun ω => by
    have hT := ((ENNReal.continuous_pow 2).tendsto _).comp (tendsto_atTop_iInf (oscillation_antitone M ω))
    exact hT.liminf_eq.symm
  refine ⟨fun hT => ?_, fun h0 => ?_⟩
  · apply le_antisymm _ bot_le
    calc (∫⁻ ω, (⨅ n, sourceL2Oscillation M n ω) ^ 2 ∂μ)
        = ∫⁻ ω, liminf (fun n => sourceL2Oscillation M n ω ^ 2) atTop ∂μ := by
          simp only [hinf]
      _ ≤ liminf (fun n => ∫⁻ ω, sourceL2Oscillation M n ω ^ 2 ∂μ) atTop :=
          lintegral_liminf_le hmeas
      _ = 0 := hT.liminf_eq
  · have hm : Measurable (fun ω => (⨅ n, sourceL2Oscillation M n ω) ^ 2) :=
      (Measurable.iInf fun n => oscillation_measurable M hM n).pow_const 2
    filter_upwards [(lintegral_eq_zero_iff hm).mp h0] with ω hω
    have hz : (⨅ n, sourceL2Oscillation M n ω) = 0 := by
      simpa using hω
    rw [(source_l2_oscillation_basic M ω).2.2]
    have := (source_l2_oscillation_basic M ω).2.1
    rwa [hz] at this

/-- Source lines 1656–1660: `X_n ≤ sup_{i≥n}|M_i - M_n| + sup_{j≥n}|M_n - M_j|
= 2 Y_n`. -/
theorem source_l2_oscillation_le_two_deviation {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sourceL2Oscillation M n ω ≤
        (⨆ i, if n ≤ i then ENNReal.ofReal |M i ω - M n ω| else 0) +
          (⨆ j, if n ≤ j then ENNReal.ofReal |M n ω - M j ω| else 0) ∧
      (⨆ i, if n ≤ i then ENNReal.ofReal |M i ω - M n ω| else 0) +
          (⨆ j, if n ≤ j then ENNReal.ofReal |M n ω - M j ω| else 0) =
        2 * sourceL2TailDeviation M n ω := by
  have hsym : (⨆ j, if n ≤ j then ENNReal.ofReal |M n ω - M j ω| else 0) =
      sourceL2TailDeviation M n ω := by
    simp only [sourceL2TailDeviation, abs_sub_comm (M n ω)]
  refine ⟨?_, by rw [hsym, two_mul]; rfl⟩
  rw [oscillation_le_iff]
  intro i j hi hj
  calc ENNReal.ofReal |M i ω - M j ω|
      ≤ ENNReal.ofReal (|M i ω - M n ω| + |M n ω - M j ω|) :=
        ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ = ENNReal.ofReal |M i ω - M n ω| + ENNReal.ofReal |M n ω - M j ω| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add (le_iSup_of_le i (by simp [hi])) (le_iSup_of_le j (by simp [hj]))

private theorem sq_iSup_ite (f : ℕ → ℝ≥0∞) (P : ℕ → Prop) [DecidablePred P] :
    (⨆ k, if P k then f k else 0) ^ 2 = ⨆ k, if P k then f k ^ 2 else 0 := by
  have h := (ENNReal.orderIsoRpow 2 two_pos).map_iSup (fun k => if P k then f k else 0)
  simp only [ENNReal.orderIsoRpow_apply, ENNReal.rpow_two] at h
  rw [h]
  refine iSup_congr fun k => ?_
  split_ifs <;> simp

private theorem deviation_sq_eq {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sourceL2TailDeviation M n ω ^ 2 = shiftedTailRawMaxSq M n ω := by
  rw [← martingaleTailMaxSq_eq_shiftedRaw, sourceL2TailDeviation, sq_iSup_ite,
    martingaleTailMaxSq]
  refine iSup_congr fun k => ?_
  split_ifs
  · rw [← ENNReal.ofReal_pow (abs_nonneg _)]
  · rfl

/-- Source lines 1661–1669 (census target `L2-tail-max-energy`): Doob's
maximal inequality for the martingale `(M_{n+k} - M_n)_{k≥0}` gives
`E(Y_n²) = E(sup_{k≥n}|M_k - M_n|²) ≤ 4 sup_{k≥n} E((M_k - M_n)²)
= 4 ∑_{k>n} E((ΔM_k)²)`, all in `[0,∞]`. -/
theorem source_l2_tail_max_energy
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ k, MemLp (M k) 2 μ) (n : ℕ) :
    Martingale (fun k ω => M (n + k) ω - M n ω) (martingaleShiftedFiltration ℱ n) μ ∧
    (∫⁻ ω, sourceL2TailDeviation M n ω ^ 2 ∂μ) =
      ∫⁻ ω, (⨆ k, if n ≤ k then ENNReal.ofReal (|M k ω - M n ω| ^ 2) else 0) ∂μ ∧
    (∫⁻ ω, sourceL2TailDeviation M n ω ^ 2 ∂μ) ≤
      4 * ⨆ k, (if n ≤ k then ENNReal.ofReal (∫ ω, (M k ω - M n ω) ^ 2 ∂μ) else 0) ∧
    (⨆ k, (if n ≤ k then ENNReal.ofReal (∫ ω, (M k ω - M n ω) ^ 2 ∂μ) else 0)) =
      ∑' i, ENNReal.ofReal (∫ ω, (M (n + i + 1) ω - M (n + i) ω) ^ 2 ∂μ) := by
  have hsupeq : (⨆ k, (if n ≤ k then ENNReal.ofReal (∫ ω, (M k ω - M n ω) ^ 2 ∂μ) else 0)) =
      martingaleTailMomentSup (μ := μ) M n := by
    rw [martingaleTailMomentSup]
    refine iSup_congr fun k => ?_
    split_ifs
    · congr 2; funext ω; rw [Real.rpow_two, sq_abs]
    · rfl
  refine ⟨shiftedIncrement_is_martingale ℱ M hM n, ?_, ?_, ?_⟩
  · refine lintegral_congr fun ω => ?_
    rw [deviation_sq_eq, ← martingaleTailMaxSq_eq_shiftedRaw, martingaleTailMaxSq]
  · rw [hsupeq]
    simp only [deviation_sq_eq]
    exact martingaleTailRawMaxSq_lintegral_le_four_tailMomentSup ℱ M hM hL2 n
  · have hpyth := (source_l2_increment_pythagoras ℱ M hM hL2).2 n
    have hnn : ∀ i, 0 ≤ ∫ ω, (M (n + i + 1) ω - M (n + i) ω) ^ 2 ∂μ := fun i =>
      integral_nonneg fun ω => sq_nonneg _
    have hpart : ∀ m, (∫ ω, (M (n + m) ω - M n ω) ^ 2 ∂μ) =
        ∑ i ∈ Finset.range m, ∫ ω, (M (n + i + 1) ω - M (n + i) ω) ^ 2 ∂μ := fun m => by
      rw [hpyth m, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr (by congr 1; omega) fun i _ => ?_
      simp only [show n + 1 + i = n + i + 1 by omega, Nat.add_sub_cancel]
    rw [ENNReal.tsum_eq_iSup_nat]
    apply le_antisymm
    · refine iSup_le fun k => ?_
      split_ifs with hk
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [hpart m, ENNReal.ofReal_sum_of_nonneg fun i _ => hnn i]
        exact le_iSup (fun m => ∑ i ∈ Finset.range m,
          ENNReal.ofReal (∫ ω, (M (n + i + 1) ω - M (n + i) ω) ^ 2 ∂μ)) m
      · exact bot_le
    · refine iSup_le fun m => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hnn i, ← hpart m]
      exact le_iSup_of_le (n + m) (by simp)

/-- Source lines 1669–1671: the right-hand side is the remainder of a
convergent series, so `E(Y_n²) → 0`, hence `E(X_n²) → 0` and the paths are
almost surely Cauchy; finally the `L²` limit and the almost-sure limit
coincide almost surely, by uniqueness of the limit in probability. -/
theorem source_l2_remainder_and_uniqueness
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) < ∞) :
    Tendsto (fun n => ∫⁻ ω, sourceL2TailDeviation M n ω ^ 2 ∂μ) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫⁻ ω, sourceL2Oscillation M n ω ^ 2 ∂μ) atTop (𝓝 0) ∧
    (∀ᵐ ω ∂μ, CauchySeq (fun n => M n ω)) ∧
    ∀ L L' : Ω → ℝ, (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) →
      Tendsto (fun n => eLpNorm (M n - L') 2 μ) atTop (𝓝 0) → L =ᵐ[μ] L' := by
  obtain ⟨hL2, -⟩ := l2Source_coordinates_and_bound_of_moment_sup ℱ M hM hBound
  have hMm : ∀ n, Measurable (M n) := fun n => ((hM.stronglyAdapted n).mono (ℱ.le n)).measurable
  let f : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (∫ ω, (M (k + 1) ω - M k ω) ^ 2 ∂μ)
  have hf : (∑' k, f k) ≠ ∞ := (source_l2_increment_energy_summable ℱ M hM hBound).2.1.ne
  have htail := ENNReal.tendsto_sum_nat_add f hf
  have hY : Tendsto (fun n => ∫⁻ ω, sourceL2TailDeviation M n ω ^ 2 ∂μ) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => 4 * ∑' k, f (k + n)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul htail (Or.inr (by simp))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
      (fun n => bot_le) fun n => ?_
    obtain ⟨-, -, hle, heq⟩ := source_l2_tail_max_energy ℱ M hM hL2 n
    refine hle.trans (le_of_eq ?_)
    rw [heq]
    congr 1
    exact tsum_congr fun i => by simp only [f, show i + n = n + i by omega]
  have hX : Tendsto (fun n => ∫⁻ ω, sourceL2Oscillation M n ω ^ 2 ∂μ) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => 4 * ∫⁻ ω, sourceL2TailDeviation M n ω ^ 2 ∂μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hY (Or.inr (by simp))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4
      (fun n => bot_le) fun n => ?_
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun ω => ?_
    obtain ⟨h1, h2⟩ := source_l2_oscillation_le_two_deviation M n ω
    calc sourceL2Oscillation M n ω ^ 2 ≤ (2 * sourceL2TailDeviation M n ω) ^ 2 :=
          pow_le_pow_left₀ (bot_le) (h1.trans h2.le) 2
      _ = 4 * sourceL2TailDeviation M n ω ^ 2 := by rw [mul_pow]; norm_num
  obtain ⟨hred1, hred2⟩ := source_l2_oscillation_reduction μ M hMm
  refine ⟨hY, hX, hred2 (hred1 hX), fun L L' hae h2 => ?_⟩
  have hmeasM : ∀ n, AEStronglyMeasurable (M n) μ := fun n => (hMm n).aestronglyMeasurable
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_ae hmeasM hae)
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) h2)

end ProSto.Martingales
