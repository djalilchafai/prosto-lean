import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import ProSto.Martingales.L2MartingaleTailEnergyControl
import ProSto.Martingales.L2MartingaleAlmostSureCauchy

set_option maxHeartbeats 400000

/-!
# Almost-sure path limit and its identification with the `L²` limit

Source: `ch-martingales.tex`, theorem `martborL2`, lines 1649–1671. The source
uses the decreasing tail oscillation and Fatou to obtain pathwise Cauchy, then
identifies the almost-sure and `L²` limits by uniqueness of convergence in
probability. This module assembles those two final steps explicitly.
-/

open Filter MeasureTheory
open scoped MeasureTheory Topology ENNReal

namespace ProSto.Martingales

/-- Norm convergence of the `L²` classes gives convergence in measure of
their chosen representatives. -/
theorem martingale_tendstoInMeasure_of_tendsto_L2Class
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hL2 : ∀ n, MemLp (M n) 2 μ)
    (Mlim : Lp ℝ 2 μ)
    (hconv : Tendsto (martingaleL2Class M hL2) atTop (𝓝 Mlim)) :
    TendstoInMeasure μ (fun n ω => M n ω) atTop (Mlim : Ω → ℝ) := by
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hLp := tendstoInMeasure_of_tendsto_Lp hconv
  exact TendstoInMeasure.congr_left (fun n => (hL2 n).coeFn_toLp) hLp

/-- Choose the real limit of a sample path when it is Cauchy; assign zero on
the exceptional non-Cauchy paths. -/
noncomputable def martingalePathwiseLimit
    {Ω : Type*} (M : ℕ → Ω → ℝ) (ω : Ω) : ℝ := by
  classical
  exact if h : CauchySeq (fun n => M n ω) then
    Classical.choose (cauchySeq_tendsto_of_complete h) else 0

/-- Almost-sure convergence to the pathwise limit follows from the course's
Doob–Fatou bound and the Cauchy criterion. -/
theorem martingale_ae_tendsto_pathwiseLimit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ)
    (C : ℝ) (hMoment : ∀ n, ∫ ω, M n ω ^ 2 ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop
      (𝓝 (martingalePathwiseLimit M ω)) := by
  have hMeas : ∀ n, Measurable (M n) := by
    intro n
    exact (hM.stronglyMeasurable n).mono (ℱ.le n) |>.measurable
  have hOsc := martingaleTailOscillation_lintegral_tendsto_zero
    ℱ M hM hL2 C hMoment
  have hCauchy := ae_cauchySeq_of_tailOscillation_lintegral_tendsto_zero
    μ M hMeas hOsc
  filter_upwards [hCauchy] with ω hω
  simpa only [martingalePathwiseLimit, dite_eq_left hω] using
    Classical.choose_spec (cauchySeq_tendsto_of_complete hω)

/-- Uniqueness in measure identifies the pathwise limit with any other limit
in probability of the same measurable sequence. This is the final argument in
the source proof. The preceding `martingale_tendstoInMeasure_of_tendsto_L2Class`
lemma supplies the conversion from `L²` convergence when the other limit is
represented by an `Lp` class. -/
theorem martingale_pathwiseLimit_ae_eq_of_tendstoInMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (Mlim : Ω → ℝ)
    (hM : ∀ n, AEStronglyMeasurable (M n) μ)
    (hPathAe : ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop
      (𝓝 (martingalePathwiseLimit M ω)))
    (hL2InMeasure : TendstoInMeasure μ (fun n ω => M n ω) atTop Mlim) :
    martingalePathwiseLimit M =ᵐ[μ] Mlim := by
  have hPathMeasure : TendstoInMeasure μ (fun n ω => M n ω) atTop
      (martingalePathwiseLimit M) :=
    tendstoInMeasure_of_tendsto_ae hM hPathAe
  exact tendstoInMeasure_ae_unique hPathMeasure hL2InMeasure

/-- Under the course's hypotheses, the sample paths converge almost surely
to the representative of the `L²` limit. -/
theorem martingale_ae_tendsto_l2Limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ)
    (C : ℝ) (hMoment : ∀ n, ∫ ω, M n ω ^ 2 ∂μ ≤ C)
    (Mlim : Lp ℝ 2 μ)
    (hL2Tendsto : Tendsto (martingaleL2Class M hL2) atTop (𝓝 Mlim)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 ((Mlim : Ω → ℝ) ω)) := by
  have hPath := martingale_ae_tendsto_pathwiseLimit ℱ M hM hL2 C hMoment
  have hL2InMeasure := martingale_tendstoInMeasure_of_tendsto_L2Class
    M hL2 Mlim hL2Tendsto
  have hMeas : ∀ n, AEStronglyMeasurable (M n) μ := by
    intro n
    exact (hM.stronglyMeasurable n).mono (ℱ.le n) |>.aestronglyMeasurable
  have hEq := martingale_pathwiseLimit_ae_eq_of_tendstoInMeasure
    M (Mlim : Ω → ℝ) hMeas hPath hL2InMeasure
  filter_upwards [hPath, hEq] with ω hPathω hEqω
  rw [← hEqω]
  exact hPathω

/-- The bounded-above range of second moments is the order-theoretic form of
the source's uniform moment bound. It yields one `L²` limit and almost-sure
convergence to the representative of that same limit. -/
theorem exists_l2_and_ae_limit_of_bddAbove_second_moment
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ) (hL2 : ∀ n, MemLp (M n) 2 μ)
    (hBound : BddAbove (Set.range fun n => ∫ ω, M n ω ^ 2 ∂μ)) :
    ∃ Mlim : Lp ℝ 2 μ,
      Tendsto (martingaleL2Class M hL2) atTop (𝓝 Mlim) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 ((Mlim : Ω → ℝ) ω)) := by
  rcases hBound with ⟨C, hC⟩
  have hMoment : ∀ n, ∫ ω, M n ω ^ 2 ∂μ ≤ C := by
    intro n
    exact hC ⟨n, rfl⟩
  obtain ⟨Mlim, hL2Tendsto⟩ := exists_l2_limit_of_uniform_second_moment
    ℱ M hM hL2 C hMoment
  have hAE := martingale_ae_tendsto_l2Limit
    ℱ M hM hL2 C hMoment Mlim hL2Tendsto
  exact ⟨Mlim, hL2Tendsto, hAE⟩

end ProSto.Martingales
