import ProSto.Martingales.LpBoundedSourceSubcriticalConvergence
import ProSto.Martingales.LpBoundedSourceTheorem

/-!
# Full `martborLp` including its subcritical proof paragraph

Source: `ch-martingales.tex:1940–2000`, especially lines 1967–1974. This
extension constructs the source subcritical argument before invoking the
maximal/dominated endpoint. Uniqueness of AE limits identifies the terminal
variables, so one L carries both the subcritical proof conclusions and every
conclusion in items (i) and (ii). Earlier frozen stages are unchanged.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- Full source theorem plus the explicitly proved intermediate chain for
all 1≤r<p: bounded L^(p/r) powers, UI by the power Vallée–Poussin potential,
and source `cvdui` convergence in Lʳ, established before the maximal step. -/
theorem martingale_or_positive_submartingale_Lp_bounded_source_with_subcritical
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ)
    (hCase : Martingale M ℱ μ ∨
      (Submartingale M ℱ μ ∧ ∀ n, 0 ≤ᵐ[μ] M n))
    (p : ℝ) (hp : 1 < p)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (|M n ω| ^ p) ∂μ) < ∞) :
    ∃ L : Ω → ℝ,
      (∀ r : ℝ, 1 ≤ r → r < p →
        (∃ C : ℝ≥0, ∀ n,
          eLpNorm (fun ω => |M n ω| ^ r) (ENNReal.ofReal (p / r)) μ ≤ C) ∧
        ProSto.Basics.IsUniformlyIntegrable μ (fun n ω => ‖M n ω‖₊ ^ r) ∧
        MemLp L (ENNReal.ofReal r) μ ∧
        Tendsto (fun n => eLpNorm (M n - L) (ENNReal.ofReal r) μ) atTop (𝓝 0)) ∧
      MemLp L (ENNReal.ofReal p) μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (M n - L) (ENNReal.ofReal p) μ) atTop (𝓝 0) ∧
      MemLp (fun ω => ⨆ n, |M n ω|) (ENNReal.ofReal p) μ ∧
      (∫ ω, (⨆ n, |M n ω|) ^ p ∂μ) ≤
        (p / (p - 1)) ^ p * ∫ ω, |L ω| ^ p ∂μ ∧
      Tendsto (fun n => ∫ ω, |M n ω| ^ p ∂μ) atTop (𝓝 (∫ ω, |L ω| ^ p ∂μ)) ∧
      Monotone (fun n => ∫ ω, |M n ω| ^ p ∂μ) ∧
      (∫ ω, |L ω| ^ p ∂μ) = ⨆ n, ∫ ω, |M n ω| ^ p ∂μ := by
  obtain ⟨hSub, _hAbs⟩ := lpSource_submartingale_and_abs ℱ M hCase
  have hMeas (n : ℕ) : Measurable (M n) :=
    ((hSub.stronglyAdapted n).mono (ℱ.le n)).measurable
  obtain ⟨C, hC⟩ := lpBounded_norm_bound_of_moment_bound M
    (fun n => (hMeas n).aestronglyMeasurable) p (by linarith) hBound
  obtain ⟨L0, hL0Int, _hL0, hAE0⟩ :=
    lpBounded_submartingale_source_ae_limit ℱ M hSub p hp ⟨C, hC⟩
  have hSubcritical (r : ℝ) (hr : 1 ≤ r) (hrp : r < p) :=
    lpSource_subcritical_convergence_of_ae_limit M hMeas L0
      hL0Int.aestronglyMeasurable hAE0 p r hr hrp hBound
  obtain ⟨L, hL, hAE, hLp, hMax, hSharp, hMoment, hMono, hSup⟩ :=
    martingale_or_positive_submartingale_Lp_bounded_source_theorem ℱ M hCase p hp hBound
  have hEq : L0 =ᵐ[μ] L := by
    filter_upwards [hAE0, hAE] with ω hω0 hω
    exact tendsto_nhds_unique hω0 hω
  refine ⟨L, ?_, hL, hAE, hLp, hMax, hSharp, hMoment, hMono, hSup⟩
  intro r hr hrp
  obtain ⟨hPowerBound, hUI, hMem, hLr⟩ := hSubcritical r hr hrp
  refine ⟨hPowerBound, hUI, hMem.ae_eq hEq, ?_⟩
  apply hLr.congr'
  filter_upwards with n
  exact eLpNorm_congr_ae (hEq.mono fun ω h => by simp [Pi.sub_apply, h])

end ProSto.Martingales
