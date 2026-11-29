import ProSto.Basics.LpConvergenceInProbability
import ProSto.Basics.CVduiConverse

/-!
# The `p ≥ 1` version of `cvdui`

Source: `ch-rappels.tex`, proof of `cvdui`, lines 945–952.

This module records the moment comparison used in the error estimate. The
full argument is assembled from Markov, the subsequence/Fatou argument, and
the `p = 1` event split, following the conversions of moments in the text.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ProSto.Basics.CVduiLp

/-- The course's power domination for real errors, in the `ENNReal` encoding:
`|x-y|^p ≤ 2^p (|x|^p + |y|^p)`. It follows from the triangle inequality and
the elementary sum-power estimate in Mathlib. -/
theorem abs_sub_rpow_le {x y : ℝ} {p : ℝ} (hp : 0 ≤ p) :
    (‖x - y‖₊ : ENNReal) ^ p ≤
      (2 : ENNReal) ^ p * ((‖x‖₊ : ENNReal) ^ p + (‖y‖₊ : ENNReal) ^ p) := by
  have htri : ‖x - y‖₊ ≤ ‖x‖₊ + ‖y‖₊ := by
    calc
      ‖x - y‖₊ = ‖x + -y‖₊ := by rw [sub_eq_add_neg]
      _ ≤ ‖x‖₊ + ‖-y‖₊ := nnnorm_add_le _ _
      _ = ‖x‖₊ + ‖y‖₊ := by simp
  have hcast : (‖x - y‖₊ : ENNReal) ≤ (‖x‖₊ : ENNReal) + (‖y‖₊ : ENNReal) := by
    exact_mod_cast htri
  calc
    (‖x - y‖₊ : ENNReal) ^ p ≤
        ((‖x‖₊ : ENNReal) + (‖y‖₊ : ENNReal)) ^ p := ENNReal.rpow_le_rpow hcast hp
    _ ≤ (2 : ENNReal) ^ p * ((‖x‖₊ : ENNReal) ^ p + (‖y‖₊ : ENNReal) ^ p) :=
      ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hp

/-- If real errors converge in probability, so do their nonnegative
`p`th powers. The threshold is changed from `ε` to `ε^(1/p)`, as required
by the source's passage to `|Xₙ−X|^p`. -/
theorem tendsto_probability_rpow_of_tendsto_probability
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (D : ℕ → Ω → NNReal)
    {p : ℝ} (hp : 0 < p)
    (hprob : ∀ ε : NNReal, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ D n ω}) atTop (𝓝 0)) :
    ∀ ε : NNReal, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ D n ω ^ p}) atTop (𝓝 0) := by
  intro ε hε
  let η : NNReal := ε ^ (1 / p)
  have hη : 0 < η := by
    dsimp [η]
    exact NNReal.rpow_pos hε
  have hsubset : ∀ n, {ω | ε ≤ D n ω ^ p} ⊆ {ω | η ≤ D n ω} := by
    intro n ω hω
    have heq : η ^ p = ε := by
      dsimp [η]
      exact NNReal.rpow_self_rpow_inv hp.ne' ε
    rw [← heq] at hω
    exact (NNReal.rpow_le_rpow_iff hp).mp hω
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp (hprob η hη)) δ hδ
  refine ⟨N, fun n hn => ?_⟩
  exact (measure_mono (hsubset n)).trans (hN n hn)

end ProSto.Basics.CVduiLp
