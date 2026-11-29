import Mathlib
import ProSto.Basics.DeltaMethod

/-!
# Convergence in probability of the selected intermediate points

Source: `ch-rappels.tex`, proof of the delta method, lines 643–650. Once
`Xₙ−bₙ → 0` in probability is known, the source uses the interval property of
the mean-value point `Yₙ`, together with `bₙ → b`, to conclude `Yₙ → b` in
probability.

This module proves exactly that step. The mean-value identity and the preceding
Slutsky argument producing `Xₙ−bₙ → 0` are not included; the pointwise interval
property is an explicit premise.
-/

open MeasureTheory Filter Topology

namespace ProSto.Basics

/-- If `Yₙ` lies between `Xₙ` and `bₙ`, then convergence of `Xₙ−bₙ` to zero
    in probability and deterministic convergence `bₙ → b` imply `Yₙ → b` in
    probability. This is the intermediate-point step in the source's delta
    method proof. -/
theorem intermediate_point_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : ℕ → Ω → ℝ) (b : ℕ → ℝ) (bLimit : ℝ)
    (hbetween : ∀ n ω, min (X n ω) (b n) ≤ Y n ω ∧
      Y n ω ≤ max (X n ω) (b n))
    (hXprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ dist (X n ω) (b n)}) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 bLimit)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ dist (Y n ω) bLimit}) atTop (𝓝 0) := by
  intro ε hε
  have hsmall : ∀ᶠ n : ℕ in atTop, dist (b n) bLimit < ε / 2 := by
    have hball : Metric.ball bLimit (ε / 2) ∈ 𝓝 bLimit :=
      Metric.ball_mem_nhds bLimit (by positivity)
    have hevent : ∀ᶠ n : ℕ in atTop, b n ∈ Metric.ball bLimit (ε / 2) :=
      hb hball
    filter_upwards [hevent] with n hn
    simpa [Metric.mem_ball, dist_comm] using hn
  have hcontrol : ∀ᶠ n : ℕ in atTop,
      μ {ω | ε ≤ dist (Y n ω) bLimit} ≤
        μ {ω | ε / 2 ≤ dist (X n ω) (b n)} := by
    filter_upwards [hsmall] with n hn
    apply measure_mono
    intro ω hω
    have hdist := dist_intermediate_le (hbetween n ω).1 (hbetween n ω).2
    have htriangle := dist_triangle (Y n ω) (b n) bLimit
    change ε ≤ dist (Y n ω) bLimit at hω
    have hsource : ε / 2 ≤ dist (X n ω) (b n) := by
      nlinarith [hω, hdist, htriangle, hn]
    exact hsource
  have hsource := hXprob (ε / 2) (by positivity)
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hsource δ hδ
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hcontrol
  refine ⟨max N N₂, ?_⟩
  intro n hn
  exact (hN₂ n (le_trans (le_max_right N N₂) hn)).trans
    (hN n (le_trans (le_max_left N N₂) hn))

end ProSto.Basics
