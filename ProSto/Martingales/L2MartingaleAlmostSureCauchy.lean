import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import ProSto.Martingales.L2MartingaleConvergenceAssembly

/-!
# Fatou's pathwise Cauchy step in the L² martingale convergence proof

Source: `ch-martingales.tex`, theorem `martborL2`, lines 1647–1672.

The source bounds the decreasing tail oscillation by twice a Doob maximal tail,
then applies Fatou. This module formalizes the Fatou-to-almost-sure-Cauchy
argument once the corresponding measurable oscillation integrals are known to
tend to zero. The Doob `p=2` derivation of that bound is the next interface to
connect.
-/

open Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace ProSto.Martingales

/-- Squared oscillation of a real sequence after time `n`, represented as an
ENNReal supremum so that it remains meaningful on every sample point. -/
noncomputable def martingaleTailOscillationSq
    {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ i, ⨆ j, if n ≤ i ∧ n ≤ j then ENNReal.ofReal ((M i ω - M j ω) ^ 2) else 0

private theorem martingaleTailOscillationSq_antitone
    {Ω : Type*} (M : ℕ → Ω → ℝ) :
    Antitone (martingaleTailOscillationSq M) := by
  intro n m hnm ω
  unfold martingaleTailOscillationSq
  apply iSup_le
  intro i
  apply iSup_le
  intro j
  by_cases hm : m ≤ i ∧ m ≤ j
  · have hn : n ≤ i ∧ n ≤ j := ⟨hnm.trans hm.1, hnm.trans hm.2⟩
    apply le_iSup_of_le i
    apply le_iSup_of_le j
    simp [hm, hn]
  · simp [hm]

private theorem martingaleTailOscillationSq_measurable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (M : ℕ → Ω → ℝ)
    (hM : ∀ n, Measurable (M n)) (n : ℕ) :
    Measurable (martingaleTailOscillationSq M n) := by
  unfold martingaleTailOscillationSq
  apply Measurable.iSup
  intro i
  apply Measurable.iSup
  intro j
  by_cases h : n ≤ i ∧ n ≤ j
  · simp only [h, ↓reduceIte]
    exact ENNReal.measurable_ofReal.comp
      (((hM i).sub (hM j)).pow_const 2)
  · simp [h]

/-- If the decreasing squared tail oscillations have integrals tending to zero,
then the sample paths are Cauchy almost surely. This is the Fatou step in the
course's proof after the Doob maximal estimate. -/
theorem ae_cauchySeq_of_tailOscillation_lintegral_tendsto_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (M : ℕ → Ω → ℝ) (hM : ∀ n, Measurable (M n))
    (hIntegral : Tendsto
      (fun n => ∫⁻ ω, martingaleTailOscillationSq M n ω ∂μ) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, CauchySeq (fun n => M n ω) := by
  let O := martingaleTailOscillationSq M
  have hMeas : ∀ n, Measurable (O n) :=
    fun n => martingaleTailOscillationSq_measurable M hM n
  have hAnti : Antitone O := martingaleTailOscillationSq_antitone M
  have hliminfPointwise (ω : Ω) :
      Filter.liminf (fun n => O n ω) atTop = ⨅ n, O n ω := by
    exact (tendsto_atTop_iInf (fun a b hab => hAnti hab ω) :
      Tendsto (fun n => O n ω) atTop (𝓝 (⨅ n, O n ω))).liminf_eq
  have hliminfIntegrals :
      Filter.liminf (fun n => ∫⁻ ω, O n ω ∂μ) atTop = 0 :=
    hIntegral.liminf_eq
  have hFatou : (∫⁻ ω, Filter.liminf (fun n : ℕ => O n ω) atTop ∂μ) ≤
      Filter.liminf (fun n : ℕ => ∫⁻ ω, O n ω ∂μ) atTop :=
    MeasureTheory.lintegral_liminf_le (u := atTop) hMeas
  have hInfIntegral : (∫⁻ ω, ⨅ n, O n ω ∂μ) = 0 := by
    have hEq : (∫⁻ ω, ⨅ n, O n ω ∂μ) =
        ∫⁻ ω, Filter.liminf (fun n => O n ω) atTop ∂μ := by
      congr 1
      funext ω
      exact (hliminfPointwise ω).symm
    apply le_antisymm _ bot_le
    calc
      (∫⁻ ω, ⨅ n, O n ω ∂μ) =
          ∫⁻ ω, Filter.liminf (fun n => O n ω) atTop ∂μ := hEq
      _ ≤ Filter.liminf (fun n => ∫⁻ ω, O n ω ∂μ) atTop := hFatou
      _ = 0 := hliminfIntegrals
  have hInfMeas : Measurable (fun ω => ⨅ n, O n ω) :=
    Measurable.iInf hMeas
  have hInfZero : (fun ω => ⨅ n, O n ω) =ᵐ[μ] 0 :=
    (MeasureTheory.lintegral_eq_zero_iff hInfMeas).mp hInfIntegral
  filter_upwards [hInfZero] with ω hω
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hEventually : ∀ᶠ n in atTop, O n ω < ENNReal.ofReal (ε ^ 2) := by
    have hTendsto := tendsto_atTop_iInf (fun a b hab => hAnti hab ω)
    rw [hω] at hTendsto
    exact hTendsto.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hεsq))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEventually
  refine ⟨N, ?_⟩
  intro i hi j hj
  have hterm : ENNReal.ofReal ((M i ω - M j ω) ^ 2) ≤ O N ω := by
    unfold O martingaleTailOscillationSq
    exact le_iSup_of_le i <| le_iSup_of_le j <| by
      simp [hi, hj]
  have hsmall : ENNReal.ofReal ((M i ω - M j ω) ^ 2) < ENNReal.ofReal (ε ^ 2) :=
    hterm.trans_lt (hN N le_rfl)
  have hreal : (M i ω - M j ω) ^ 2 < ε ^ 2 :=
    (ENNReal.ofReal_lt_ofReal_iff hεsq).mp hsmall
  rw [Real.dist_eq]
  have habs : |M i ω - M j ω| < ε := by
    have hnonneg : 0 ≤ |M i ω - M j ω| := abs_nonneg _
    nlinarith [sq_abs (M i ω - M j ω)]
  simpa [abs_sub_comm] using habs

end ProSto.Martingales
