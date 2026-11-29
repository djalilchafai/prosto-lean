import ProSto.Martingales.L2BoundedSourceTheorem

/-!
# Statement of the theorem `martborL2` and its surrounding remarks

Source: `ch-martingales.tex`, theorem `martborL2` (lines 1602–1613) and the
remarks of lines 1615–1620. Boundedness in `L²` is the extended condition
`sup_n E(M_n²) < ∞` with `E(M_n²) = ∫⁻ ofReal (M_n²)`, so no integrability
premise is added beyond the martingale property. `⟨M⟩_∞` is the extended
increasing limit `obliqueBracketInfinity` of the predictable bracket; the
theorem proves it integrable, so its real value is meaningful.
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ProSto.Martingales

/-- Source lines 1602–1612: an `L²`-bounded martingale has a limit
`M_∞ ∈ L²`, reached almost surely and in `L²`; hence in `L¹`,
`E(M_0) = E(M_∞)`, and `E(M_0²) = E(M_∞²) - E(⟨M⟩_∞)`. -/
theorem source_l2_bounded_martingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) < ∞) :
    ∃ L : Ω → ℝ, MemLp L 2 μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (M n - L) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (M n - L) 1 μ) atTop (𝓝 0) ∧
      (∫ ω, M 0 ω ∂μ) = ∫ ω, L ω ∂μ ∧
      ENNRealMemL1 μ (obliqueBracketInfinity (μ := μ) ℱ M) ∧
      (∫ ω, M 0 ω ^ 2 ∂μ) = (∫ ω, L ω ^ 2 ∂μ) -
        ∫ ω, (obliqueBracketInfinity (μ := μ) ℱ M ω).toReal ∂μ :=
  l2Bounded_martingale_full_source_theorem ℱ M hM hBound

/-- Source lines 1615–1616: a martingale is constant in mean, and when it is
bounded in `L²` it converges (almost surely, and in `L²`). -/
theorem source_l2_constant_mean_bounded_converges
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hBound : (⨆ n, ∫⁻ ω, ENNReal.ofReal (M n ω ^ 2) ∂μ) < ∞) :
    (∀ n, ∫ ω, M n ω ∂μ = ∫ ω, M 0 ω ∂μ) ∧
    ∃ L : Ω → ℝ, (∀ᵐ ω ∂μ, Tendsto (fun n => M n ω) atTop (𝓝 (L ω))) ∧
      Tendsto (fun n => eLpNorm (M n - L) 2 μ) atTop (𝓝 0) := by
  refine ⟨fun n => ?_, ?_⟩
  · have h := hM.setIntegral_eq (Nat.zero_le n) (s := Set.univ) MeasurableSet.univ
    simpa only [Measure.restrict_univ] using h.symm
  · obtain ⟨L, -, hae, h2, -⟩ := l2Bounded_martingale_full_source_theorem ℱ M hM hBound
    exact ⟨L, hae, h2⟩

private theorem integral_abs_rpow_eq_norm_toLp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} (p : ℝ) (hp : 1 ≤ p)
    (f : Ω → ℝ) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∫ ω, |f ω| ^ p ∂μ) = ‖hf.toLp f‖ ^ p := by
  have hp0 : 0 < p := by linarith
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by simp [hp0]) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _) _),
    Real.rpow_inv_rpow (integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _) hp0.ne']
  simp only [Real.norm_eq_abs]

/-- Source lines 1618–1620: if `X_n → X_∞` in `Lᵖ` (`1 ≤ p < ∞`) then
`E(|X_n|^p) → E(|X_∞|^p)`, by continuity of the `Lᵖ` norm. -/
theorem source_lp_moment_continuity
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} (p : ℝ) (hp : 1 ≤ p)
    (X : ℕ → Ω → ℝ) (Xinf : Ω → ℝ) (hX : ∀ n, MemLp (X n) (ENNReal.ofReal p) μ)
    (hXinf : MemLp Xinf (ENNReal.ofReal p) μ)
    (hconv : Tendsto (fun n => eLpNorm (X n - Xinf) (ENNReal.ofReal p) μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |X n ω| ^ p ∂μ) atTop (𝓝 (∫ ω, |Xinf ω| ^ p ∂μ)) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  have hL : Tendsto (fun n => (hX n).toLp (X n)) atTop (𝓝 (hXinf.toLp Xinf)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hconv.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [(hX n).coeFn_toLp, hXinf.coeFn_toLp] with ω h1 h2
    simp [h1, h2]
  have hn := (continuous_norm.tendsto _).comp hL
  have hpow := ((Real.continuousAt_rpow_const _ p (Or.inr (by linarith))).tendsto).comp hn
  simp only [integral_abs_rpow_eq_norm_toLp p hp _ (hX _),
    integral_abs_rpow_eq_norm_toLp p hp _ hXinf]
  exact hpow

end ProSto.Martingales
