import ProSto.Martingales.WaldStoppedBracketMCT
import ProSto.Martingales.DoobStoppingSourceProcess
import ProSto.Martingales.L2BoundedSourceConvergence
import Mathlib.Probability.Moments.Variance

/-! Wald's formulas, source `ch-martingales.tex:1676–1714`.
The hypotheses are the original square-integrable martingale, finite stopping
time and integrable stopped bracket. The proof bounds the stopped second
moments using the stopped-bracket identity, uses bracket MCT and the earlier
orthogonal-increment/Hilbert L² convergence argument, and identifies the limit
by eventual constancy at every finite stopping time. -/
open MeasureTheory Filter
open scoped Topology BigOperators
namespace ProSto.Martingales

theorem wald_stopped_second_moment {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime ℱ T) (n : ℕ) :
    (∫ ω, stoppedProcess M T n ω ^ 2 ∂μ) =
      (∫ ω, M 0 ω ^ 2 ∂μ) +
      ∫ ω, stoppedProcess (obliqueBracket ℱ μ M) T n ω ∂μ := by
  have hW := (doobStopping_source_stopped_process μ ℱ M T hT).1 hM
  have hcoords := memLp_stoppedProcess hT hL2
  have hb := integral_obliqueBracket_eq_secondMoment_sub ℱ (stoppedProcess M T) hW hcoords n
  have he := integral_congr_ae (wald_stopped_bracket ℱ M hL2 hT n)
  have hzero : stoppedProcess M T 0 = M 0 := by
    funext ω
    exact stoppedProcess_eq_of_le (u := M) (i := 0) bot_le
  rw [hzero] at hb
  linarith

/-- The source proof's convergence and all four Wald conclusions, from only
its original assumptions. -/
theorem wald_source_convergence_and_formulas
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime ℱ T) (hTfin : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hBracket : Integrable (stoppedValue (obliqueBracket ℱ μ M) T) μ) :
    MemLp (stoppedValue M T) 2 μ ∧
    Tendsto (fun n => eLpNorm (stoppedProcess M T n - stoppedValue M T) 2 μ)
      atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (stoppedProcess M T n - stoppedValue M T) 1 μ)
      atTop (𝓝 0) ∧
    (∫ ω, stoppedValue M T ω ∂μ) = (∫ ω, M 0 ω ∂μ) ∧
    (∫ ω, stoppedValue M T ω ^ 2 ∂μ) = (∫ ω, M 0 ω ^ 2 ∂μ) +
      (∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ) ∧
    ProbabilityTheory.variance (stoppedValue M T) μ =
      ProbabilityTheory.variance (M 0) μ +
        (∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ) := by
  let W := stoppedProcess M T
  have hW : Martingale W ℱ μ := (doobStopping_source_stopped_process μ ℱ M T hT).1 hM
  have hcoords : ∀ n, MemLp (W n) 2 μ := memLp_stoppedProcess hT hL2
  have hbint (n : ℕ) : Integrable (stoppedProcess (obliqueBracket ℱ μ M) T n) μ :=
    (wald_integrable_finite_bracket ℱ W n).congr (wald_stopped_bracket ℱ M hL2 hT n)
  have hbound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (W n ω ^ 2) ∂μ) < ⊤ := by
    apply (secondMomentSup_lt_top_iff_uniformBound W hcoords).2
    refine ⟨(∫ ω, M 0 ω ^ 2 ∂μ) + ∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ, ?_⟩
    intro n
    rw [wald_stopped_second_moment ℱ M hM hL2 hT n]
    have hi := integral_mono_ae (hbint n) hBracket
      (wald_stopped_bracket_le_terminal ℱ M hTfin n)
    linarith
  obtain ⟨L, hL, hAE, h2, h1, hmean, hsecond⟩ :=
    l2Bounded_martingale_source_convergence ℱ W hW hbound
  have hterminal : L =ᵐ[μ] stoppedValue M T := by
    filter_upwards [hAE, hTfin] with ω hω ht
    exact tendsto_nhds_unique hω (wald_stoppedProcess_tendsto M ht)
  have hterminalLp : MemLp (stoppedValue M T) 2 μ := (memLp_congr_ae hterminal).mp hL
  have hnorm (p : ENNReal) (n : ℕ) :
      eLpNorm (W n - stoppedValue M T) p μ = eLpNorm (W n - L) p μ := by
    apply eLpNorm_congr_ae
    filter_upwards [hterminal] with ω hω
    simp only [Pi.sub_apply, hω]
  have ht2 : Tendsto (fun n => eLpNorm (W n - stoppedValue M T) 2 μ) atTop (𝓝 0) := by
    simpa only [hnorm] using h2
  have ht1 : Tendsto (fun n => eLpNorm (W n - stoppedValue M T) 1 μ) atTop (𝓝 0) := by
    simpa only [hnorm] using h1
  have hzero : W 0 = M 0 := by
    funext ω
    exact stoppedProcess_eq_of_le (u := M) (i := 0) bot_le
  have hm : (∫ ω, stoppedValue M T ω ∂μ) = ∫ ω, M 0 ω ∂μ := by
    rw [hzero] at hmean
    exact (integral_congr_ae hterminal).symm.trans hmean.symm
  have hsquare : (∫ ω, L ω ^ 2 ∂μ) = ∫ ω, stoppedValue M T ω ^ 2 ∂μ :=
    integral_congr_ae (hterminal.fun_comp fun x : ℝ => x^2)
  rw [hsquare] at hsecond
  have hbconv := wald_stopped_bracket_mct ℱ M hL2 hT hTfin hBracket
  have henergy : (∫ ω, stoppedValue M T ω ^ 2 ∂μ) = (∫ ω, M 0 ω ^ 2 ∂μ) +
      ∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ := by
    apply tendsto_nhds_unique hsecond
    convert tendsto_const_nhds.add hbconv using 1
    funext n
    exact wald_stopped_second_moment ℱ M hM hL2 hT n
  refine ⟨hterminalLp, ht2, ht1, hm, henergy, ?_⟩
  rw [ProbabilityTheory.variance_eq_sub hterminalLp,
    ProbabilityTheory.variance_eq_sub (hL2 0)]
  change (∫ ω, stoppedValue M T ω ^ 2 ∂μ) - (∫ ω, stoppedValue M T ω ∂μ)^2 =
    (∫ ω, M 0 ω ^ 2 ∂μ) - (∫ ω, M 0 ω ∂μ)^2 + _
  rw [hm, henergy]
  ring

/-- The four conclusions of the original Wald theorem. -/
theorem wald_source
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ n, MemLp (M n) 2 μ) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime ℱ T) (hTfin : ∀ᵐ ω ∂μ, T ω ≠ ⊤)
    (hBracket : Integrable (stoppedValue (obliqueBracket ℱ μ M) T) μ) :
    MemLp (stoppedValue M T) 2 μ ∧
    (∫ ω, stoppedValue M T ω ∂μ) = (∫ ω, M 0 ω ∂μ) ∧
    (∫ ω, stoppedValue M T ω ^ 2 ∂μ) = (∫ ω, M 0 ω ^ 2 ∂μ) +
      (∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ) ∧
    ProbabilityTheory.variance (stoppedValue M T) μ =
      ProbabilityTheory.variance (M 0) μ +
        (∫ ω, stoppedValue (obliqueBracket ℱ μ M) T ω ∂μ) := by
  have h := wald_source_convergence_and_formulas ℱ M hM hL2 hT hTfin hBracket
  exact ⟨h.1, h.2.2.2⟩

end ProSto.Martingales
