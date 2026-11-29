import Mathlib

/-!
# Tail events for almost-sure convergence

Source: `ch-rappels.tex`, proof of “Relations entre convergences”, lines
312–327. The text writes the almost-sure convergence event as a countable
intersection of countable unions of tail intersections, then uses continuity
from below for the tail intersections. This module formalizes that tail-event
limit for a fixed positive tolerance. -/

open MeasureTheory
open Filter
open Topology

namespace ProSto.Basics

/-- For an almost-surely convergent real sequence, the probability that every
term from index `m` onwards is within a fixed positive tolerance of zero tends
to one. The sets are the nested tail intersections appearing in
`ch-rappels.tex:317, 323–325`; their union is the fixed-tolerance part of the
almost-sure convergence event. -/
theorem almostSure_tail_intersection_probability_tendsto_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (hY : ∀ n, Measurable (Y n))
    (h_ae : ∀ᵐ ω ∂μ, Filter.Tendsto (fun n => Y n ω) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto
      (fun m => μ {ω | ∀ n, m ≤ n → |Y n ω| ≤ c}) atTop (𝓝 1) := by
  let B : ℕ → Set Ω := fun n => {ω | |Y n ω| ≤ c}
  let A : ℕ → Set Ω := fun m => {ω | ∀ n, m ≤ n → ω ∈ B n}
  have hB_meas : ∀ n, MeasurableSet (B n) := by
    intro n
    exact measurableSet_le (measurable_abs.comp (hY n)) measurable_const
  have hA_meas : ∀ m, MeasurableSet (A m) := by
    intro m
    dsimp [A]
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => by
      by_cases hmn : m ≤ n
      · simpa [hmn] using hB_meas n
      · simp [hmn]
  have hA_mono : Monotone A := by
    intro m m' hmm' ω hω n hmn
    exact hω n (le_trans hmm' hmn)
  have h_eventually_bound : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, |Y n ω| ≤ c := by
    filter_upwards [h_ae] with ω hω
    have h_eventually_ball : ∀ᶠ n in atTop, Y n ω ∈ Metric.ball 0 c :=
      hω.eventually (Metric.ball_mem_nhds 0 hc)
    filter_upwards [h_eventually_ball] with n hn
    have hn' : dist (Y n ω) 0 < c := hn
    simpa [Real.dist_eq] using hn'.le
  have h_union_ae : (⋃ m, A m) ∈ ae μ := by
    filter_upwards [h_eventually_bound] with ω hω
    obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 hω
    exact Set.mem_iUnion.2 ⟨m, fun n hmn => hm n hmn⟩
  have h_union_meas : MeasurableSet (⋃ m, A m) :=
    MeasurableSet.iUnion hA_meas
  have h_union_full : μ (⋃ m, A m) = 1 := by
    have hnull : μ (⋃ m, A m)ᶜ = 0 := ae_iff.mp h_union_ae
    rw [measure_compl h_union_meas (measure_ne_top μ _), measure_univ] at hnull
    have hge : 1 ≤ μ (⋃ m, A m) := (tsub_eq_zero_iff_le.mp hnull)
    have hle : μ (⋃ m, A m) ≤ μ Set.univ :=
      measure_mono (Set.subset_univ (⋃ m, A m))
    exact le_antisymm (by simpa [measure_univ] using hle) hge
  have h_tail_measure :
      Filter.Tendsto (fun m => μ (A m)) atTop (𝓝 (μ (⋃ m, A m))) :=
    tendsto_measure_iUnion_atTop hA_mono
  have h_tail_measure_one : Filter.Tendsto (fun m => μ (A m)) atTop (𝓝 1) := by
    simpa [h_union_full] using h_tail_measure
  simpa [A, B] using h_tail_measure_one

/-- Each tail intersection in the preceding theorem is contained in every
fixed-tolerance event occurring after its starting index, matching the final
monotonicity comparison in `ch-rappels.tex:325–327`. -/
theorem almostSure_tail_intersection_subset
    {Ω : Type*} (Y : ℕ → Ω → ℝ) (c : ℝ) (m n : ℕ) (hmn : m ≤ n) :
    {ω | ∀ j, m ≤ j → |Y j ω| ≤ c} ⊆ {ω | |Y n ω| ≤ c} := by
  intro ω hω
  exact hω n hmn

/-- Consequently, for each fixed `c > 0`, the probabilities of the events
`|Y n| ≤ c` tend to one. This is the final monotonicity comparison of
`ch-rappels.tex:325–327`, now stated as convergence rather than its liminf
lower bound. -/
theorem almostSure_tolerance_event_probability_tendsto_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (hY : ∀ n, Measurable (Y n))
    (h_ae : ∀ᵐ ω ∂μ, Filter.Tendsto (fun n => Y n ω) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c) :
    Filter.Tendsto (fun n => μ {ω | |Y n ω| ≤ c}) atTop (𝓝 1) := by
  let A : ℕ → Set Ω := fun m => {ω | ∀ j, m ≤ j → |Y j ω| ≤ c}
  have hA : Filter.Tendsto (fun m => μ (A m)) atTop (𝓝 1) := by
    simpa [A] using almostSure_tail_intersection_probability_tendsto_one μ Y hY h_ae c hc
  rw [ENNReal.tendsto_atTop (by simp : (1 : ENNReal) ≠ ⊤)]
  intro δ hδ
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop (by simp : (1 : ENNReal) ≠ ⊤)).mp hA δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have hlower : 1 - δ ≤ μ (A N) := (hN N le_rfl).1
  have h_subset : A N ⊆ {ω | |Y n ω| ≤ c} := by
    exact almostSure_tail_intersection_subset Y c N n hn
  have hmeasure : μ (A N) ≤ μ {ω | |Y n ω| ≤ c} := measure_mono h_subset
  have hupper : μ {ω | |Y n ω| ≤ c} ≤ 1 := by
    calc
      μ {ω | |Y n ω| ≤ c} ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := by simp [measure_univ]
  exact ⟨hlower.trans hmeasure, hupper.trans (by simp)⟩

end ProSto.Basics
