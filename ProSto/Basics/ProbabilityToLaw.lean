import ProSto.Basics.ProbabilityToLawExpectationSplit

/-!
# Convergence in probability implies convergence against bounded uniformly continuous tests

Source: `ch-rappels.tex`, proof at lines 328–341. The course applies the
expectation split to continuous periodic or compactly supported test functions.
Both classes are treated here through their explicit properties: continuity,
a uniform bound, and the stated uniform-continuity modulus. The proof chooses
`η` first, then its distance threshold `δ`, and finally the index from
convergence in probability, in the same order as the text. No Portmanteau or
prepackaged weak-convergence theorem is used. The result is convergence of
test-function expectations, which is the source's criterion for convergence
in law in this setting.
-/

open MeasureTheory
open Filter
open Topology

namespace ProSto.Basics

/-- For a bounded uniformly continuous real test function, convergence in
probability makes the test-function expectations converge. This assembles the
explicit estimate in `ProbabilityToLawExpectationSplit` with the course's
successive choice of tolerances. -/
theorem probability_implies_test_expectation_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Xn : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (hX : Measurable X)
    (f : ℝ → ℝ) (hf : Continuous f)
    (B : ℝ) (hBound : ∀ x, |f x| ≤ B)
    (hUniform : ∀ η > 0, ∃ δ > 0, ∀ x y,
      |x - y| ≤ δ → |f x - f y| ≤ η)
    (hProb : ∀ δ > 0,
      Tendsto (fun n => μ.real {ω | δ ≤ |Xn n ω - X ω|}) atTop (𝓝 0)) :
    Tendsto
      (fun n => |(∫ ω, f (Xn n ω) ∂μ) - ∫ ω, f (X ω) ∂μ|)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro τ hτ
  let η : ℝ := τ / 3
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨δ, hδ, hmod⟩ := hUniform η hη
  have hB : 0 ≤ B := le_trans (abs_nonneg (f 0)) (hBound 0)
  let ρ : ℝ := η / (2 * B + 1)
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hProb δ hδ) ρ hρ
  refine ⟨N, fun n hn => ?_⟩
  let p : ℝ := μ.real {ω | δ ≤ |Xn n ω - X ω|}
  have hp_nonneg : 0 ≤ p := by
    dsimp [p]
    rw [Measure.real_def]
    exact ENNReal.toReal_nonneg
  have hp_lt : p < ρ := by
    have hdist := hN n hn
    dsimp [p] at hdist ⊢
    have hevent_nonneg : 0 ≤ μ.real {ω | δ ≤ |Xn n ω - X ω|} := by
      rw [Measure.real_def]
      exact ENNReal.toReal_nonneg
    simpa [Real.dist_eq, abs_of_nonneg hevent_nonneg] using hdist
  have hsplit := probability_test_function_expectation_split μ
    (Xn n) X (hXn n) hX f hf B η δ hB hη.le hδ hBound hmod
  have hcoeff : 2 * B * ρ ≤ η := by
    dsimp [ρ]
    have hden : 0 < 2 * B + 1 := by linarith
    calc
      2 * B * (η / (2 * B + 1)) = (2 * B * η) / (2 * B + 1) := by ring
      _ ≤ η := (div_le_iff₀ hden).2 (by nlinarith [hB, hη])
  calc
    dist (|(∫ ω, f (Xn n ω) ∂μ) - ∫ ω, f (X ω) ∂μ|) 0 =
        |(∫ ω, f (Xn n ω) ∂μ) - ∫ ω, f (X ω) ∂μ| := by simp
    _ ≤ η + 2 * B * p := by simpa [p] using hsplit
    _ ≤ η + 2 * B * ρ := by
      have hmul : 2 * B * p ≤ 2 * B * ρ :=
        mul_le_mul_of_nonneg_left (le_of_lt hp_lt) (by positivity)
      nlinarith [hmul]
    _ ≤ η + η := by nlinarith [hcoeff]
    _ < τ := by dsimp [η]; linarith

end ProSto.Basics
