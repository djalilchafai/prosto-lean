import ProSto.Martingales.DoobPositiveSupermartingaleThresholdDiverges
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Fatou removes the drift truncation from the second-moment bound

Source: `ch-martingales.tex`, proof of `doobsurmartpos`, lines 1777–1789.
For each fixed `n`, integer thresholds `R=r` tend to infinity and the stopped
martingale value is eventually exactly `M n` on every path. Fatou's lemma and
the uniform finite-horizon estimate therefore give `E[M_n²]≤1`.

The source Doob decomposition and pathwise assumptions remain explicit. This
module proves the source's Fatou passage, not the earlier derivation of those
inputs or the subsequent martingale convergence conclusion.
-/

open Filter MeasureTheory
open Topology
open scoped ENNReal

namespace ProSto.Martingales

/-- The full source step from the stopped estimate to the untruncated second
moment. The sequence of integer thresholds is used to express `R→∞`; the
pointwise eventual equality is supplied by the preceding threshold lemma. -/
theorem doobPositiveSupermartingale_secondMoment_le_one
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
    ∫ ω, (M n ω) ^ 2 ∂μ ≤ 1 := by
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
      Filter.liminf (fun r => ∫⁻ ω, f r ω ∂μ) atTop ≤ 1 := by
    exact Filter.liminf_le_of_frequently_le'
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
  have hSqMeas : AEStronglyMeasurable (fun ω => (M n ω) ^ 2) μ := by
    have hMMeas : AEStronglyMeasurable (M n) μ :=
      ((hM.stronglyAdapted n).mono (ℱ.le n)).aestronglyMeasurable
    have hSq : AEStronglyMeasurable (fun ω => (M n ω) ^ 2) μ := by
      convert hMMeas.mul hMMeas using 1
      ext ω
      simp [pow_two]
    exact hSq
  have hSqNonneg : 0 ≤ᵐ[μ] fun ω => (M n ω) ^ 2 := by
    filter_upwards with ω
    exact sq_nonneg _
  have hSqIntegrable : Integrable (fun ω => (M n ω) ^ 2) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable hSqMeas hSqNonneg).1
    exact ne_of_lt (lt_of_le_of_lt hFatouBound (by norm_num))
  have hRealEq :
      ENNReal.ofReal (∫ ω, (M n ω) ^ 2 ∂μ) =
        ∫⁻ ω, ENNReal.ofReal ((M n ω) ^ 2) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hSqIntegrable hSqNonneg
  have hToReal := ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞)
    (le_trans (le_of_eq hRealEq) hFatouBound)
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hSqNonneg), ENNReal.toReal_one] at hToReal
  exact hToReal

end ProSto.Martingales
