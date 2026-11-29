import ProSto.Basics.MarkovInequality

/-!
# Moment convergence implies convergence in probability

Source: `ch-rappels.tex`, “Relations entre convergences”, lines 306–311.

We use the preceding Markov proof with `U x = x^p`, using `NNReal.rpow` for
real `p > 0`. No convergence theorem for `L^p` is used: convergence is deduced
from the explicit event bound.
-/

open MeasureTheory
open Filter
open Topology

namespace ProSto.Basics

/-- The second displayed inequality in `ch-rappels.tex:309–310`, for a real
positive moment. It is Markov's inequality with the increasing function
`U x = x^p`. -/
theorem markov_moment_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → NNReal) (hZ : Measurable Z) {p : ℝ} (hp : 0 < p)
    (ε : NNReal) (hε : 0 < ε) :
    μ {ω | ε ≤ Z ω} ≤
      (∫⁻ ω, ((Z ω) ^ p : NNReal) ∂μ) / (ε ^ p : NNReal) := by
  have hU_monotone : Monotone (fun x : NNReal => x ^ p) := by
    exact NNReal.monotone_rpow_of_nonneg hp.le
  have hU_positive : 0 < ε ^ p := NNReal.rpow_pos hε
  simpa using
    (markov_inequality_from_pointwise_bound μ Z hZ (fun x => x ^ p)
      hU_monotone ε hε hU_positive)

/-- If the `p`th moments of nonnegative errors tend to zero, then for every
positive threshold the probabilities of exceeding that threshold tend to
zero. This is the explicit Markov squeeze proving convergence in probability.
-/
theorem moment_tendsto_zero_implies_probability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → NNReal) (hZ : ∀ n, Measurable (Z n))
    {p : ℝ} (hp : 0 < p)
    (h_moment : Filter.Tendsto (fun n => ∫⁻ ω, ((Z n ω) ^ p : NNReal) ∂μ)
      atTop (𝓝 0))
    (ε : NNReal) (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε ≤ Z n ω}) atTop (𝓝 0) := by
  let c : ENNReal := (ε ^ p : NNReal)
  have hc : c ≠ 0 := by
    exact ENNReal.coe_ne_zero.mpr (NNReal.rpow_pos hε).ne'
  have hc_pos : 0 < c := by
    exact ENNReal.coe_pos.mpr (NNReal.rpow_pos hε)
  have hc_top : c ≠ ⊤ := by simp [c]
  have h_div : Filter.Tendsto
      (fun n => (∫⁻ ω, ((Z n ω) ^ p : NNReal) ∂μ) / c)
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp h_moment) (c * δ)
      (ENNReal.mul_pos hc hδ.ne')
    refine ⟨N, fun n hn => ?_⟩
    apply (ENNReal.div_le_iff_le_mul (Or.inl hc) (Or.inl hc_top)).2
    calc
      (∫⁻ ω, ((Z n ω) ^ p : NNReal) ∂μ) ≤ c * δ := hN n hn
      _ = δ * c := mul_comm _ _
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp h_div) δ hδ
  refine ⟨N, fun n hn => ?_⟩
  exact (markov_moment_bound μ (Z n) (hZ n) hp ε hε).trans (hN n hn)

/-- Real-valued error version: if the `p`th absolute moments of `Y n` tend to
zero, then `Y n` tends to zero in probability. In applications, take
`Y n = X n - X`; this is exactly the passage in the course from convergence
in mean of order `p` to convergence in probability. -/
theorem real_moment_tendsto_zero_implies_probability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (hY : ∀ n, Measurable (Y n))
    {p : ℝ} (hp : 0 < p)
    (h_moment : Filter.Tendsto
      (fun n => ∫⁻ ω, ((‖Y n ω‖₊) ^ p : NNReal) ∂μ) atTop (𝓝 0))
    (ε : NNReal) (hε : 0 < ε) :
    Filter.Tendsto (fun n => μ {ω | ε ≤ ‖Y n ω‖₊}) atTop (𝓝 0) := by
  let Z : ℕ → Ω → NNReal := fun n ω => ‖Y n ω‖₊
  have hZ : ∀ n, Measurable (Z n) := by
    intro n
    exact measurable_nnnorm.comp (hY n)
  exact moment_tendsto_zero_implies_probability μ Z hZ hp (by simpa [Z] using h_moment) ε hε

end ProSto.Basics
