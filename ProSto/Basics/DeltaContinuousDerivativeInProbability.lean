import ProSto.Basics.DeltaIntermediateConvergenceInProbability

/-!
# Continuity of the derivative preserves the intermediate-point limit

Source: `ch-rappels.tex`, delta-method proof, lines 648–650. The source first
obtains `Yₙ → b` in probability from the interval property, then uses
continuity of `f′` at `b` to conclude `f′(Yₙ) → f′(b)` in probability.
This module states the latter implication for any function continuous at
`b`, and packages it immediately after
`intermediate_point_tendstoInMeasure`. It does not prove the final product
limit or invoke Slutsky a second time.
-/

open MeasureTheory Filter Topology

namespace ProSto.Basics

/-- A continuous map at the limiting point preserves convergence in
probability, in the event-based formulation used in the delta-method
development. -/
theorem continuousAt_map_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : ℕ → Ω → ℝ)
    (hYmeas : ∀ n, Measurable (Y n))
    (b : ℝ) (g : ℝ → ℝ) (hgmeas : Measurable g)
    (hg : ContinuousAt g b)
    (hYprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ dist (Y n ω) b}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ dist (g (Y n ω)) (g b)}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨η, hη, hmod⟩ := (Metric.continuousAt_iff.mp hg) ε hε
  have _hYeventMeas (n : ℕ) : MeasurableSet {ω | η ≤ dist (Y n ω) b} := by
    change MeasurableSet ((fun ω => dist (Y n ω) b) ⁻¹' Set.Ici η)
    exact MeasurableSet.preimage measurableSet_Ici
      (measurable_dist.comp ((hYmeas n).prodMk measurable_const))
  have hgYmeas (n : ℕ) : Measurable (fun ω => g (Y n ω)) :=
    hgmeas.comp (hYmeas n)
  have _hgEventMeas (n : ℕ) :
      MeasurableSet {ω | ε ≤ dist (g (Y n ω)) (g b)} := by
    change MeasurableSet ((fun ω => dist (g (Y n ω)) (g b)) ⁻¹' Set.Ici ε)
    exact MeasurableSet.preimage measurableSet_Ici
      (measurable_dist.comp ((hgYmeas n).prodMk measurable_const))
  have hcontrol : ∀ᶠ n : ℕ in atTop,
      μ {ω | ε ≤ dist (g (Y n ω)) (g b)} ≤
        μ {ω | η ≤ dist (Y n ω) b} := by
    filter_upwards with n
    apply measure_mono
    intro ω hω
    by_contra hbad
    have hnear : dist (Y n ω) b < η := lt_of_not_ge hbad
    have hclose := hmod hnear
    exact (not_lt_of_ge hω) hclose
  have hsource := hYprob η hη
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hsource δ hδ
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 hcontrol
  refine ⟨max N N₂, ?_⟩
  intro n hn
  exact (hN₂ n (le_trans (le_max_right N N₂) hn)).trans
    (hN n (le_trans (le_max_left N N₂) hn))

/-- Source-ordered delta-method step: first apply the interval argument to
obtain `Yₙ → b` in probability, then compose with a function continuous at
`b`. Taking `g = fun x => f.deriv x` gives the stated convergence of
`f′(Yₙ)` to `f′(b)`; differentiability beyond continuity of the derivative
is not needed for this step. -/
theorem intermediate_derivative_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : ℕ → Ω → ℝ) (b : ℕ → ℝ) (bLimit : ℝ)
    (hbetween : ∀ n ω, min (X n ω) (b n) ≤ Y n ω ∧
      Y n ω ≤ max (X n ω) (b n))
    (hXprob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ dist (X n ω) (b n)}) atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 bLimit))
    (hYmeas : ∀ n, Measurable (Y n))
    (g : ℝ → ℝ) (hgmeas : Measurable g) (hg : ContinuousAt g bLimit) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => μ {ω | ε ≤ dist (g (Y n ω)) (g bLimit)})
        atTop (𝓝 0) := by
  have hYprob := intermediate_point_tendstoInMeasure μ X Y b bLimit
    hbetween hXprob hb
  exact continuousAt_map_tendstoInMeasure μ Y hYmeas bLimit g hgmeas hg hYprob

end ProSto.Basics
