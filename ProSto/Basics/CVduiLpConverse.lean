import ProSto.Basics.CVduiLpErrorUniformIntegrability
import ProSto.Basics.CVduiBorelCantelliSubsequence
import ProSto.Basics.CVduiProbabilityToL1

/-!
# Converse implication of `cvdui` for `p ≥ 1`

Source: `ch-rappels.tex`, proof of `cvdui`, lines 945–952. We extract an
almost-surely convergent subsequence, apply Fatou to the `p`th absolute
moments, prove UI of the powered errors by the event criterion, then apply
the already formalized `p = 1` event/complement split to those powers.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProSto.Basics.CVduiLpConverse

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem powered_limit_moment_le_liminf
    {μ : Measure Ω} (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXnmeas : ∀ n, Measurable (Xn n)) {p : ℝ} (φ : ℕ → ℕ)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => Xn (φ k) ω) atTop (𝓝 (X ω))) :
    (∫⁻ ω, (‖X ω‖₊ : ENNReal) ^ p ∂μ) ≤
      Filter.liminf (fun k => ∫⁻ ω, (‖Xn (φ k) ω‖₊ : ENNReal) ^ p ∂μ) atTop := by
  let f : ℕ → Ω → ENNReal := fun k ω => (‖Xn (φ k) ω‖₊ : ENNReal) ^ p
  let g : Ω → ENNReal := fun ω => (‖X ω‖₊ : ENNReal) ^ p
  have hfmeas : ∀ k, Measurable (f k) := by
    intro k
    change Measurable (fun ω => ((‖Xn (φ k) ω‖₊ : ENNReal) ^ p))
    exact (ENNReal.continuous_rpow_const (y := p)).measurable.comp
      (ENNReal.continuous_coe.measurable.comp
        (continuous_nnnorm.measurable.comp (hXnmeas (φ k))))
  have hpoint : ∀ᵐ ω ∂μ, Tendsto (fun k => f k ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hlim] with ω hω
    have hnorm : Tendsto (fun k => ‖Xn (φ k) ω‖₊) atTop (𝓝 ‖X ω‖₊) :=
      (continuous_nnnorm.tendsto (X ω)).comp hω
    have hcoe : Tendsto (fun k => (‖Xn (φ k) ω‖₊ : ENNReal)) atTop
        (𝓝 (‖X ω‖₊ : ENNReal)) :=
      (ENNReal.continuous_coe.tendsto ‖X ω‖₊).comp hnorm
    have hpow : Tendsto (fun k => (‖Xn (φ k) ω‖₊ : ENNReal) ^ p) atTop
        (𝓝 ((‖X ω‖₊ : ENNReal) ^ p)) :=
      ((ENNReal.continuous_rpow_const (y := p)).tendsto _).comp hcoe
    simpa [f, g] using hpow
  have hfatou := lintegral_liminf_le'
    (μ := μ) (f := f) (u := atTop) (fun k => (hfmeas k).aemeasurable)
  have hliminf : ∀ᵐ ω ∂μ, Filter.liminf (fun k => f k ω) atTop = g ω := by
    filter_upwards [hpoint] with ω hω
    exact hω.liminf_eq
  calc
    ∫⁻ ω, g ω ∂μ = ∫⁻ ω, Filter.liminf (fun k => f k ω) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hliminf] with ω hω
      exact hω.symm
    _ ≤ Filter.liminf (fun k => ∫⁻ ω, f k ω ∂μ) atTop := hfatou

/-- Convergence in probability and UI of `|Xₙ|^p` imply that `X` has a finite
`p`th moment and that the powered errors converge to zero in integral. The
subsequence/Fatou step and the subsequent UI/probability split follow the
sequence of arguments in the course. -/
theorem finite_moment_and_error_moments_tendsto_zero
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXnmeas : ∀ n, Measurable (Xn n))
    {p : ℝ} (hp : 1 ≤ p)
    (hXnUI : ProSto.Basics.HasUniformAbsoluteContinuity μ
      (fun n ω => ‖Xn n ω‖₊ ^ p))
    (X : Ω → ℝ) (hXmeas : Measurable X)
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ |Xn n ω - X ω|}) atTop (𝓝 0)) :
    (∫⁻ ω, (‖X ω‖₊ : ENNReal) ^ p ∂μ < ∞) ∧
    Tendsto (fun n => ∫⁻ ω, (‖Xn n ω - X ω‖₊ : ENNReal) ^ p ∂μ)
      atTop (𝓝 0) := by
  have hXnUIcopy := hXnUI
  rcases hXnUI with ⟨⟨C, hCtop, hXnMoment⟩, hXnEvent⟩
  obtain ⟨φ, _hφstrict, hφae⟩ :=
    ProSto.Basics.exists_strictMono_subsequence_tendsto_ae_of_tendsto_probability
      μ Xn X hprob
  have hfatou := powered_limit_moment_le_liminf (μ := μ) Xn X hXnmeas
    (p := p) φ hφae
  have hsubbound : ∀ k, ∫⁻ ω, (‖Xn (φ k) ω‖₊ : ENNReal) ^ p ∂μ ≤ C := by
    intro k
    simpa only [← ENNReal.coe_rpow_of_nonneg _ (le_trans (by norm_num) hp)] using hXnMoment (φ k)
  have hlimsup : Filter.limsup
      (fun k => ∫⁻ ω, (‖Xn (φ k) ω‖₊ : ENNReal) ^ p ∂μ) atTop ≤ C :=
    Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hsubbound)
  have hliminf : Filter.liminf
      (fun k => ∫⁻ ω, (‖Xn (φ k) ω‖₊ : ENNReal) ^ p ∂μ) atTop ≤ C :=
    (Filter.liminf_le_limsup (f := atTop)).trans hlimsup
  have hXpow : ∫⁻ ω, (‖X ω‖₊ ^ p : ENNReal) ∂μ < ∞ :=
    lt_of_le_of_lt hfatou (hliminf.trans_lt hCtop)
  have hXpowNN : ∫⁻ ω, (‖X ω‖₊ ^ p : NNReal) ∂μ < ∞ := by
    simpa only [ENNReal.coe_rpow_of_nonneg _ (le_trans (by norm_num) hp)] using hXpow
  have hDUI := ProSto.Basics.CVduiLpErrorUniformIntegrability.powered_real_errors_haveUniformAbsoluteContinuity
    Xn hXnmeas hp hXnUIcopy X hXmeas hXpowNN
  let D : ℕ → Ω → NNReal := fun n ω => ‖Xn n ω - X ω‖₊
  let E : ℕ → Ω → NNReal := fun n ω => D n ω ^ p
  have hDmeas : ∀ n, Measurable (D n) := by
    intro n
    exact measurable_nnnorm.comp ((hXnmeas n).sub hXmeas)
  have hEmeas : ∀ n, Measurable (E n) := by
    intro n
    exact (NNReal.continuous_rpow_const (le_trans (by norm_num) hp)).measurable.comp (hDmeas n)
  have hprobNN : ∀ ε : NNReal, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ D n ω}) atTop (𝓝 0) := by
    intro ε hε
    have hεreal : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    convert hprob (ε : ℝ) hεreal using 1
    ext n
    congr 1
  have hEprob := ProSto.Basics.CVduiLp.tendsto_probability_rpow_of_tendsto_probability
    μ D (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hp) (by simpa [D] using hprobNN)
  have hEUI : ProSto.Basics.HasUniformAbsoluteContinuity μ E := by
    simpa [E, D] using hDUI
  have hEintegral :=
    ProSto.Basics.CVduiProbabilityToL1.tendsto_lintegral_zero_of_uniformAbsoluteContinuity_and_probability
      E hEmeas hEUI (by simpa [E, D] using hEprob)
  refine ⟨hXpow, ?_⟩
  simpa only [E, D, ← ENNReal.coe_rpow_of_nonneg _ (le_trans (by norm_num) hp)] using hEintegral

end ProSto.Basics.CVduiLpConverse
