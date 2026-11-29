import ProSto.Martingales.LpBoundedSourceAlmostSureLimit
import ProSto.Martingales.DoobMaximalLpMemLp

/-!
# Moment and norm interfaces for `martborLp`

Source: `ch-martingales.tex:martborLp`, lines 1943–1966. Extended moments
retain infinity rather than totalizing a real integral. Their uniform finite
bound implies exactly the finite norm bound needed for the source L¹/Fatou
step. The maximal `MemLp` result then follows by the already proved Doob
maximal inequality and monotone convergence.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- A uniform bound on extended absolute pth moments gives uniform finite
Lᵖ norms. Measurability is supplied by the adapted source process. -/
theorem lpBounded_norm_bound_of_moment_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (M : ℕ → Ω → ℝ) (hMeas : ∀ n, AEStronglyMeasurable (M n) μ)
    (p : ℝ) (hp : 0 < p)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) < ∞) :
    ∃ C : ℝ≥0, ∀ n, eLpNorm (M n) (ENNReal.ofReal p) μ ≤ C := by
  let B : ℝ≥0∞ := ⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ
  have hFinite : B ^ (1 / p) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hBound.ne
  refine ⟨(B ^ (1 / p)).toNNReal, fun n => ?_⟩
  rw [ENNReal.coe_toNNReal hFinite,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top (hMeas n), ENNReal.toReal_ofReal hp.le]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  calc
    (∫⁻ ω, ‖M n ω‖ₑ ^ p ∂μ) = ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ := by
      apply lintegral_congr
      intro ω
      rw [← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    _ ≤ B := le_iSup_of_le n le_rfl

/-- The extended running absolute maximum belongs to Lᵖ directly from the
original uniform moment bound, by Doob maximal inequality and MCT. -/
theorem lpBounded_abs_maximum_memLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hAbs : Submartingale (fun n ω => |M n ω|) ℱ μ)
    (p : ℝ) (hp : 1 < p)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) < ∞) :
    MemLp (doobMaximalProcessENN (fun n ω => |M n ω|)) (ENNReal.ofReal p) μ := by
  apply (doob_terminal_moments_finite_iff_memLp_maximum μ ℱ
    (fun n ω => |M n ω|) hAbs
    (fun n => Filter.Eventually.of_forall fun ω => abs_nonneg _) p hp).mp
  simpa only [doobTerminalMomentsSupENN, abs_nonneg, max_eq_right] using hBound

end ProSto.Martingales
