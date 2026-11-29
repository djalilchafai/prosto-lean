import ProSto.Basics.CVduiBorelCantelliSubsequence
import ProSto.Basics.CVduiFatouIntegrability
import ProSto.Basics.CVduiRealDifferenceUI

/-!
# Converse direction of the improved dominated convergence theorem

Source: `ch-rappels.tex`, theorem `cvdui` and its converse proof, lines
894–943. The proof follows the text: extract an almost-surely convergent
subsequence by Borel–Cantelli, use Fatou to prove `X` integrable, obtain UI of
the real errors by the event criterion, then apply the real-valued
event/complement split to get convergence of the first absolute moments.

The sequence is indexed by `ℕ`, as in the subsequence argument in the course.
Uniform integrability and L¹ moments use NNReal absolute values, while
probability convergence is stated with the real absolute-value events.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProSto.Basics.CVduiConverse

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem ofReal_abs_eq_coe_nnnorm (x : ℝ) :
    ENNReal.ofReal |x| = (‖x‖₊ : ENNReal) := by
  simpa [Real.norm_eq_abs] using (ENNReal.coe_nnreal_eq (‖x‖₊)).symm

/-- The converse implication in `cvdui`: convergence in probability and
uniform integrability of `(Xₙ)` imply that `X` is integrable and that the
first absolute moments of `Xₙ-X` tend to zero. -/
theorem integrable_and_tendsto_l1_of_tendsto_probability_and_uniformIntegrability
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (hXnmeas : ∀ n, Measurable (Xn n))
    (_hXnL1 : ∀ n, Integrable (Xn n) μ)
    (hXnUI : ProSto.Basics.HasUniformAbsoluteContinuity μ
      (fun n ω => ‖Xn n ω‖₊))
    (X : Ω → ℝ) (hXmeas : Measurable X)
    (hprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ |Xn n ω - X ω|}) atTop (𝓝 0)) :
    Integrable X μ ∧
      Tendsto (fun n => ∫⁻ ω, (‖Xn n ω - X ω‖₊ : ENNReal) ∂μ)
        atTop (𝓝 0) := by
  have hXnUIcopy := hXnUI
  rcases hXnUI with ⟨⟨C, hCtop, hXnMoment⟩, _hXnEvent⟩
  obtain ⟨φ, _hφstrict, hφae⟩ :=
    ProSto.Basics.exists_strictMono_subsequence_tendsto_ae_of_tendsto_probability
      μ Xn X hprob
  let f : ℕ → Ω → ℝ := fun k ω => Xn (φ k) ω
  have hfmeas : ∀ k, Measurable (f k) := by
    intro k
    exact hXnmeas (φ k)
  have hfae : ∀ᵐ ω ∂μ, Tendsto (fun k => f k ω) atTop (𝓝 (X ω)) := by
    simpa [f] using hφae
  have hfbnd : ∀ k, ∫⁻ ω, ENNReal.ofReal |f k ω| ∂μ ≤ C := by
    intro k
    simpa only [f, ofReal_abs_eq_coe_nnnorm] using hXnMoment (φ k)
  have hXintegrable :=
    ProSto.Basics.integrable_limit_of_ae_tendsto_of_lintegral_abs_bounded
      μ f X hfmeas hXmeas hfae hCtop hfbnd
  have hXfinite : ∫⁻ ω, (‖X ω‖₊ : ENNReal) ∂μ < ∞ := by
    have hfiniteNorm :
        ∫⁻ ω, ENNReal.ofReal ‖X ω‖ ∂μ < ∞ :=
      (hasFiniteIntegral_iff_norm X).mp hXintegrable.hasFiniteIntegral
    simpa only [Real.norm_eq_abs, ofReal_abs_eq_coe_nnnorm] using hfiniteNorm
  have hXmomentBound : ∃ Cx : ENNReal, Cx < ∞ ∧
      ∫⁻ ω, (‖X ω‖₊ : ENNReal) ∂μ ≤ Cx :=
    ⟨∫⁻ ω, (‖X ω‖₊ : ENNReal) ∂μ, hXfinite, le_rfl⟩
  refine ⟨hXintegrable, ?_⟩
  exact ProSto.Basics.CVduiRealDifferenceUI.tendsto_integral_abs_real_error_of_UI_and_probability
      Xn hXnmeas hXnUIcopy X hXmeas hXmomentBound hprob

end ProSto.Basics.CVduiConverse
