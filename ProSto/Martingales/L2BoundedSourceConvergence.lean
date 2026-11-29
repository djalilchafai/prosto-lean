import ProSto.Martingales.L2MartingaleL1Consequences
import ProSto.Martingales.DoobBracketL2BoundedEquivalence

/-!
# Original-premise L² martingale convergence

Source: `ch-martingales.tex:martborL2`, lines 1602–1671. The actual finite
extended second-moment supremum supplies every coordinate's square
integrability and the uniform real second-moment bound. The existing source
orthogonal-increment/Hilbert-completion and Doob-tail/Fatou-Cauchy argument
then gives one L²/AE limit. The continuous L²→L¹ inclusion gives L¹
convergence and expectation conservation. No Lᵖ convergence theorem is used.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProSto.Martingales

/-- The source's actual finite second-moment supremum supplies all
square-integrability and real-bound interfaces required by the L² proof. -/
theorem l2Source_coordinates_and_bound_of_moment_sup
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) < ∞) :
    (∀ n, MemLp (M n) 2 μ) ∧ BddAbove (Set.range fun n => ∫ ω, M n ω ^ 2 ∂μ) := by
  have hL2 (n : ℕ) : MemLp (M n) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hM.integrable n).aestronglyMeasurable).mpr
    refine ⟨((hM.integrable n).aestronglyMeasurable.pow 2), ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => sq_nonneg (M n ω))).mpr
    exact lt_of_le_of_lt (le_iSup_of_le n le_rfl) hBound
  obtain ⟨C, hC⟩ := (secondMomentSup_lt_top_iff_uniformBound M hL2).mp hBound
  exact ⟨hL2, ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩⟩

/-- The square norm is the second moment of a real L² representative. -/
theorem l2Source_norm_sq_eq_integral_sq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (F : Lp ℝ 2 μ) : ‖F‖ ^ 2 = ∫ ω, (F : Ω → ℝ) ω ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [L2.inner_def, RCLike.inner_apply, conj_trivial]
  congr 1
  funext ω
  ring

/-- Continuity of the L² norm gives exactly the second-moment convergence
recalled just before the source proof. -/
theorem l2Source_second_moments_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hL2 : ∀ n, MemLp (M n) 2 μ)
    (F : Lp ℝ 2 μ)
    (hF : Tendsto (martingaleL2Class M hL2) atTop (𝓝 F)) :
    Tendsto (fun n => ∫ ω, M n ω ^ 2 ∂μ) atTop (𝓝 (∫ ω, (F : Ω → ℝ) ω ^ 2 ∂μ)) := by
  have ht := hF.norm.pow 2
  rw [l2Source_norm_sq_eq_integral_sq F] at ht
  exact ht.congr' (Filter.Eventually.of_forall fun n => martingaleL2Class_norm_sq_eq_integral_sq M hL2 n)

/-- Original bounded-second-moment hypotheses alone yield AE, L² and L¹
convergence to the same square-integrable limit, with the source expectation
and second-moment convergence conclusions. -/
theorem l2Bounded_martingale_source_convergence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) < ∞) :
    ∃ L : Ω → ℝ, MemLp L 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (M n - L) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0) ∧
      (∫ ω, M 0 ω ∂μ) = ∫ ω, L ω ∂μ ∧
      Tendsto (fun n => ∫ ω, M n ω ^ 2 ∂μ) atTop (𝓝 (∫ ω, L ω ^ 2 ∂μ)) := by
  obtain ⟨hL2, hRealBound⟩ := l2Source_coordinates_and_bound_of_moment_sup ℱ M hM hBound
  obtain ⟨F, hF, hAE⟩ := exists_l2_and_ae_limit_of_bddAbove_second_moment ℱ M hM hL2 hRealBound
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hL2Class := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (martingaleL2Class M hL2) F).mp hF
  have hL2Norm : Tendsto (fun n => eLpNorm (M n - (F : Ω → ℝ)) 2 μ) atTop (𝓝 0) := by
    apply hL2Class.congr'
    filter_upwards with n
    apply eLpNorm_congr_ae
    filter_upwards [(hL2 n).coeFn_toLp] with ω hω
    simp only [Pi.sub_apply, martingaleL2Class, hω]
  have hL1Norm : Tendsto (fun n => eLpNorm (M n - (F : Ω → ℝ)) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL2Norm
      (fun _ => bot_le) (fun _ => eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  exact ⟨F, Lp.memLp F, hAE, hL2Norm, hL1Norm,
    integral_initial_eq_integral_l2_limit ℱ M hM hL2 F hF,
    l2Source_second_moments_tendsto M hL2 F hF⟩

end ProSto.Martingales
