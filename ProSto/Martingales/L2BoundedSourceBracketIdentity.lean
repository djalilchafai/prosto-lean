import ProSto.Martingales.L2BoundedSourceConvergence
import ProSto.Martingales.SquareSubmartingale
import ProSto.Martingales.SubmartingaleIntegralMonotonicity

/-!
# The terminal bracket energy identity in `martborL2`

Source: `ch-martingales.tex:martborL2`, lines 1610–1615. Second-moment
convergence by norm continuity identifies the monotone supremum of second
moments with the terminal second moment. The source bracket MCT formula then
yields E[M₀²]=E[L²]−E[⟨M⟩∞], including proved integrability/finiteness of
the bracket. This is a continuation of the original L² proof, independent
of positive-supermartingale, Krickeberg and Lᵖ convergence results.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProSto.Martingales

/-- The source's terminal bracket identity, after second-moment convergence.
Every finite-bracket and infinite-bracket integrability premise is derived
from the original second-moment bound. -/
theorem l2Source_bracket_energy_identity_of_second_moments_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) < ∞)
    (L : Ω → ℝ)
    (hMoment : Tendsto (fun n => ∫ ω, M n ω ^ 2 ∂μ) atTop (𝓝 (∫ ω, L ω ^ 2 ∂μ))) :
    ENNRealMemL1 μ (obliqueBracketInfinity (μ := μ) ℱ M) ∧
      (∫ ω, M 0 ω ^ 2 ∂μ) = (∫ ω, L ω ^ 2 ∂μ) -
        ∫ ω, (obliqueBracketInfinity (μ := μ) ℱ M ω).toReal ∂μ := by
  obtain ⟨hL2, hRealBound⟩ := l2Source_coordinates_and_bound_of_moment_sup ℱ M hM hBound
  have hUniform : UniformSecondMomentBound μ M := by
    obtain ⟨C, hC⟩ := hRealBound
    exact ⟨C, fun n => hC (Set.mem_range_self n)⟩
  have hBracket := (martingaleL2Bounded_iff_obliqueBracketInfinity_memL1 ℱ M hM hL2).mp hUniform
  have hBracketMeas : Measurable (obliqueBracketInfinity (μ := μ) ℱ M) :=
    Measurable.iSup fun n => ENNReal.measurable_ofReal.comp (measurable_obliqueBracket ℱ M n)
  have hMomentEq (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) =
      ENNReal.ofReal (∫ ω, M n ω ^ 2 ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hL2 n).integrable_sq
      (Filter.Eventually.of_forall fun ω => sq_nonneg (M n ω))).symm
  have hSqSub := square_of_martingale_is_submartingale μ ℱ M hM hL2
  have hMono : Monotone (fun n => ∫ ω, M n ω ^ 2 ∂μ) := by
    intro i j hij
    exact submartingale_integral_mono ℱ _ hSqSub hij
  have hMonoENN : Monotone (fun n => ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) := by
    intro i j hij
    change (∫⁻ ω, ENNReal.ofReal (M i ω ^ 2) ∂μ) ≤
      ∫⁻ ω, ENNReal.ofReal (M j ω ^ 2) ∂μ
    rw [hMomentEq i, hMomentEq j]
    exact ENNReal.ofReal_le_ofReal (hMono hij)
  have hENNLimit : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) atTop
      (𝓝 (ENNReal.ofReal (∫ ω, L ω ^ 2 ∂μ))) := by
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hMoment).congr'
      (Filter.Eventually.of_forall fun n => (hMomentEq n).symm)
  have hSup : (⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) =
      ENNReal.ofReal (∫ ω, L ω ^ 2 ∂μ) :=
    tendsto_nhds_unique (tendsto_atTop_iSup hMonoENN) hENNLimit
  have hInitialLe : (∫⁻ ω, ENNReal.ofReal (M 0 ω ^ 2) ∂μ) ≤
      ENNReal.ofReal (∫ ω, L ω ^ 2 ∂μ) := by
    rw [← hSup]
    exact le_iSup_of_le 0 le_rfl
  have hBracketIntegral : (∫ ω, (obliqueBracketInfinity (μ := μ) ℱ M ω).toReal ∂μ) =
      (∫ ω, L ω ^ 2 ∂μ) - ∫ ω, M 0 ω ^ 2 ∂μ := by
    rw [integral_toReal hBracketMeas.aemeasurable (hBracket.1.mono fun _ h => lt_top_iff_ne_top.mpr h),
      lintegral_obliqueBracketInfinity_eq_sup_moment_sub_initial ℱ M hM hL2,
      hSup, ENNReal.toReal_sub_of_le hInitialLe ENNReal.ofReal_ne_top,
      hMomentEq 0, ENNReal.toReal_ofReal (integral_nonneg fun ω => sq_nonneg (L ω)),
      ENNReal.toReal_ofReal (integral_nonneg fun ω => sq_nonneg (M 0 ω))]
  exact ⟨hBracket, by linarith⟩

end ProSto.Martingales
