import ProSto.Martingales.DoobPositiveSupermartingaleFatou
import ProSto.Martingales.L2MartingaleAlmostSureLimit
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Convergence of the martingale part in `doobsurmartpos`

Source: `ch-martingales.tex`, proof of `doobsurmartpos`, lines 1805–1808.
The course applies its bounded `L²`-martingale convergence theorem after the
fixed-time Fatou estimate. This module supplies the needed `MemLp` hypotheses
from the ENNReal Fatou bound and obtains convergence in `L²` and almost surely
to a representative of the same `L²` limit.

The Doob decomposition and its structural hypotheses remain explicit. The
following convergence of `Y`, construction of `A∞`, and inverse-transform
conclusion are not included.
-/

open Filter MeasureTheory
open scoped Topology ENNReal

namespace ProSto.Martingales

/-- The source's Fatou estimate implies `MemLp` for each martingale value.
The ENNReal Fatou bound is reproduced explicitly here because it is the step
that establishes integrability before the real second-moment estimate. -/
theorem doobPositiveSupermartingale_martingalePart_memLp_two
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (Y M A : ℕ → Ω → ℝ) (n : ℕ)
    (hM : Martingale M ℱ μ)
    (hAadapted : ∀ k, StronglyMeasurable[ℱ k] (A (k + 1)))
    (hDecomp : ∀ k ω, Y k ω = Y 0 ω + M k ω + A k ω)
    (hYadapted : ∀ k, StronglyMeasurable[ℱ k] (Y k))
    (hA0 : ∀ ω, A 0 ω = 0)
    (hAmono : ∀ k ω, A k ω ≤ A (k + 1) ω)
    (hYrange : ∀ k ω, 0 ≤ Y k ω ∧ Y k ω ≤ 1) :
    MemLp (M n) 2 μ := by
  classical
  let stopped (r : ℕ) : ℕ → Ω → ℝ := fun j ω =>
    doobPositiveMartingaleStoppedAt M
      (doobPositiveDriftTruncationTime A (r : ℝ)) j ω
  let f (r : ℕ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal ((stopped r n ω) ^ 2)
  have hStoppedMartingale (r : ℕ) : Martingale (stopped r) ℱ μ := by
    dsimp [stopped]
    exact doobPositiveDriftStoppedMartingale ℱ M A hM (r : ℝ) hAadapted
  have hStoppedAdapted (r : ℕ) : StronglyAdapted ℱ (stopped r) :=
    (hStoppedMartingale r).stronglyAdapted
  have hStoppedBound (r : ℕ) : ∀ᵐ ω ∂μ, ‖stopped r n ω‖ ≤ 1 + (r : ℝ) := by
    filter_upwards with ω
    dsimp [stopped]
    exact doobPositiveStoppedMartingale_abs_le Y M A (r : ℝ)
      (by exact_mod_cast (Nat.zero_le r)) hDecomp hYrange hA0 hAmono n ω
  have hStoppedL2 (r : ℕ) : MemLp (stopped r n) 2 μ :=
    MemLp.of_bound (μ := μ) (p := 2)
      ((hStoppedAdapted r n).mono (ℱ.le n)).aestronglyMeasurable
      (1 + (r : ℝ)) (hStoppedBound r)
  have hStoppedEstimate (r : ℕ) :
      ∫ ω, (stopped r n ω) ^ 2 ∂μ ≤ 1 := by
    dsimp [stopped]
    exact doobPositiveDriftStoppedSecondMoment_le_one ℱ Y M A
      (r : ℝ) n (by exact_mod_cast (Nat.zero_le r)) hM hAadapted
      hDecomp hYadapted hA0 hAmono hYrange
  have hIntegralBound (r : ℕ) : ∫⁻ ω, f r ω ∂μ ≤ 1 := by
    have hNonneg : 0 ≤ᵐ[μ] fun ω => (stopped r n ω) ^ 2 := by
      filter_upwards with ω
      exact sq_nonneg _
    calc
      ∫⁻ ω, f r ω ∂μ =
          ENNReal.ofReal (∫ ω, (stopped r n ω) ^ 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hStoppedL2 r).integrable_sq
          hNonneg).symm
      _ ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal (hStoppedEstimate r)
  have hPointwiseEventually (ω : Ω) :
      ∀ᶠ r : ℕ in atTop, f r ω = ENNReal.ofReal ((M n ω) ^ 2) := by
    filter_upwards
      [doobPositiveMartingaleStoppedAt_natThreshold_eventually_eq M A n ω]
      with r hr
    simp [f, stopped, hr]
  have hLiminfPointwise (ω : Ω) :
      Filter.liminf (fun r => f r ω) atTop = ENNReal.ofReal ((M n ω) ^ 2) := by
    have hTendsto : Tendsto (fun r => f r ω) atTop
        (𝓝 (ENNReal.ofReal ((M n ω) ^ 2))) :=
      tendsto_nhds_of_eventually_eq (hPointwiseEventually ω)
    exact hTendsto.liminf_eq
  have hMeasurable (r : ℕ) : Measurable (f r) := by
    have hStoppedMeas : Measurable (stopped r n) :=
      ((hStoppedAdapted r n).mono (ℱ.le n)).measurable
    have hSq : Measurable (fun ω => (stopped r n ω) ^ 2) := by
      convert hStoppedMeas.mul hStoppedMeas using 1
      ext ω
      simp [pow_two]
    exact ENNReal.measurable_ofReal.comp hSq
  have hFatou :
      (∫⁻ ω, Filter.liminf (fun r => f r ω) atTop ∂μ) ≤
        Filter.liminf (fun r => ∫⁻ ω, f r ω ∂μ) atTop :=
    MeasureTheory.lintegral_liminf_le (u := atTop) hMeasurable
  have hLiminfIntegralLe :
      Filter.liminf (fun r => ∫⁻ ω, f r ω ∂μ) atTop ≤ 1 :=
    Filter.liminf_le_of_frequently_le'
      (Filter.Frequently.of_forall hIntegralBound)
  have hFatouBound :
      ∫⁻ ω, ENNReal.ofReal ((M n ω) ^ 2) ∂μ ≤ 1 := by
    have hEq :
        (∫⁻ ω, ENNReal.ofReal ((M n ω) ^ 2) ∂μ) =
          ∫⁻ ω, Filter.liminf (fun r => f r ω) atTop ∂μ := by
      congr 1
      funext ω
      exact (hLiminfPointwise ω).symm
    calc
      ∫⁻ ω, ENNReal.ofReal ((M n ω) ^ 2) ∂μ =
          ∫⁻ ω, Filter.liminf (fun r => f r ω) atTop ∂μ := hEq
      _ ≤ Filter.liminf (fun r => ∫⁻ ω, f r ω ∂μ) atTop := hFatou
      _ ≤ 1 := hLiminfIntegralLe
  have hMeas : AEStronglyMeasurable (M n) μ :=
    ((hM.stronglyAdapted n).mono (ℱ.le n)).aestronglyMeasurable
  have hSqMeas : Measurable (fun ω => (M n ω) ^ 2) := by
    have hm : Measurable (M n) :=
      ((hM.stronglyAdapted n).mono (ℱ.le n)).measurable
    convert hm.mul hm using 1
    ext ω
    simp [pow_two]
  have hSqNonneg : 0 ≤ᵐ[μ] fun ω => (M n ω) ^ 2 := by
    filter_upwards with ω
    exact sq_nonneg _
  have hSqInt : Integrable (fun ω => (M n ω) ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      hSqMeas.aestronglyMeasurable hSqNonneg).1 <| by
        apply ne_of_lt
        exact lt_of_le_of_lt hFatouBound (by norm_num)
  exact (memLp_two_iff_integrable_sq hMeas).2 hSqInt

/-- Applying the course's bounded `L²`-martingale convergence result to the
second-moment bound from `doobsurmartpos`. -/
theorem doobPositiveSupermartingale_martingalePart_converges
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (Y M A : ℕ → Ω → ℝ)
    (hM : Martingale M ℱ μ)
    (hAadapted : ∀ k, StronglyMeasurable[ℱ k] (A (k + 1)))
    (hDecomp : ∀ k ω, Y k ω = Y 0 ω + M k ω + A k ω)
    (hYadapted : ∀ k, StronglyMeasurable[ℱ k] (Y k))
    (hA0 : ∀ ω, A 0 ω = 0)
    (hAmono : ∀ k ω, A k ω ≤ A (k + 1) ω)
    (hYrange : ∀ k ω, 0 ≤ Y k ω ∧ Y k ω ≤ 1) :
    ∃ Mlim : Lp ℝ 2 μ,
      Tendsto (martingaleL2Class M (fun n =>
        doobPositiveSupermartingale_martingalePart_memLp_two
          ℱ Y M A n hM hAadapted hDecomp hYadapted hA0 hAmono hYrange))
        atTop (𝓝 Mlim) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 ((Mlim : Ω → ℝ) ω)) := by
  let hL2 : ∀ n, MemLp (M n) 2 μ := fun n =>
    doobPositiveSupermartingale_martingalePart_memLp_two
      ℱ Y M A n hM hAadapted hDecomp hYadapted hA0 hAmono hYrange
  have hMoment (n : ℕ) : ∫ ω, M n ω ^ 2 ∂μ ≤ 1 :=
    doobPositiveSupermartingale_secondMoment_le_one
      ℱ Y M A n hM hAadapted hDecomp hYadapted hA0 hAmono hYrange
  have hBound : BddAbove (Set.range fun n => ∫ ω, M n ω ^ 2 ∂μ) :=
    ⟨1, fun x hx => by
      obtain ⟨n, rfl⟩ := hx
      exact hMoment n⟩
  exact exists_l2_and_ae_limit_of_bddAbove_second_moment
    ℱ M hM hL2 hBound

end ProSto.Martingales
