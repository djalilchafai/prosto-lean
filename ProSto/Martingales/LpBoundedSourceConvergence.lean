import ProSto.Martingales.LpBoundedSourceDominatedConvergence
import ProSto.Martingales.DoobPowerMomentMonotonicity

/-!
# Source Lᵖ bounded martingale convergence

Source: `ch-martingales.tex:martborLp`, lines 1940–2000. Both original
process cases are included. The actual finite extended absolute moment
supremum supplies the L¹ bound and Fatou limit, then Doob/MCT supplies the
maximal dominator. Dominated convergence gives Lᵖ and moment convergence.
Conditional Jensen makes the moments monotone, identifying their supremum.
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace ProSto.Martingales

/-- The source process alternatives give a submartingale and an absolute
value submartingale, deriving rather than assuming the latter. -/
theorem lpSource_submartingale_and_abs
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hCase : Martingale M ℱ μ ∨
      (Submartingale M ℱ μ ∧ ∀ n, 0 ≤ᵐ[μ] M n)) :
    Submartingale M ℱ μ ∧ Submartingale (fun n ω => |M n ω|) ℱ μ := by
  rcases hCase with hMart | ⟨hSub, hPos⟩
  · exact ⟨hMart.submartingale,
      abs_of_martingale_is_submartingale μ ℱ M hMart (fun n => (hMart.integrable n).abs)⟩
  · refine ⟨hSub, hSub.congr ?_ ?_⟩
    · intro n
      simpa [Real.norm_eq_abs] using (hSub.stronglyAdapted n).norm
    · intro n
      filter_upwards [hPos n] with ω hω
      exact (abs_of_nonneg hω).symm

/-- All convergence and moment-equality assertions of `martborLp`, from
the original process alternatives and finite uniform absolute moments. -/
theorem lpBounded_source_convergence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hCase : Martingale M ℱ μ ∨
      (Submartingale M ℱ μ ∧ ∀ n, 0 ≤ᵐ[μ] M n))
    (p : ℝ) (hp : 1 < p)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) < ∞) :
    ∃ L : Ω → ℝ, MemLp L (ENNReal.ofReal p) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (M n - L) (ENNReal.ofReal p) μ) atTop (𝓝 0) ∧
      MemLp (lpSourceMaximalReal M) (ENNReal.ofReal p) μ ∧
      (∀ᵐ ω ∂μ, (∀ n, |M n ω| ≤ lpSourceMaximalReal M ω) ∧
        |L ω| ≤ lpSourceMaximalReal M ω) ∧
      Tendsto (fun n => ∫ ω, |M n ω| ^ p ∂μ) atTop (𝓝 (∫ ω, |L ω| ^ p ∂μ)) ∧
      Monotone (fun n => ∫ ω, |M n ω| ^ p ∂μ) ∧
      (∫ ω, |L ω| ^ p ∂μ) = ⨆ n, ∫ ω, |M n ω| ^ p ∂μ := by
  obtain ⟨hSub, hAbs⟩ := lpSource_submartingale_and_abs ℱ M hCase
  have hMeas (n : ℕ) := (hSub.integrable n).aestronglyMeasurable
  obtain ⟨C, hC⟩ := lpBounded_norm_bound_of_moment_bound M hMeas p (by linarith) hBound
  obtain ⟨L, _hLint, hL, hAE⟩ :=
    lpBounded_submartingale_source_ae_limit ℱ M hSub p hp ⟨C, hC⟩
  have hMax := lpBounded_abs_maximum_memLp ℱ M hAbs p hp hBound
  obtain ⟨hS, hSnonneg, hDom⟩ := lpBounded_maximal_real_dominates ℱ M hAbs.stronglyAdapted p L hAE hMax
  obtain ⟨hMoment, hLp⟩ := lpSource_dominated_moments_and_Lp M hMeas L
    (lpSourceMaximalReal M) p hp hL hS hSnonneg (hDom.mono fun _ h => h.1) hAE
  have hp0 : 0 < p := by linarith
  have hMomentInt (n : ℕ) : Integrable (fun ω => |M n ω| ^ p) μ := by
    have hMem : MemLp (M n) (ENNReal.ofReal p) μ :=
      lt_of_le_of_lt (hC n) ENNReal.coe_lt_top
    simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
      hMem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hMono : Monotone (fun n => ∫ ω, |M n ω| ^ p ∂μ) := by
    intro i j hij
    exact (positive_submartingale_rpow_moment_mono μ ℱ (fun n ω => |M n ω|) hAbs
      (fun n => Filter.Eventually.of_forall fun ω => abs_nonneg _) p hp i j hij (hMomentInt j)).2
  have hSup := tendsto_atTop_ciSup hMono hMoment.isBoundedUnder_le.bddAbove_range
  exact ⟨L, hL, hAE, hLp, hS, hDom, hMoment, hMono, tendsto_nhds_unique hMoment hSup⟩

end ProSto.Martingales
