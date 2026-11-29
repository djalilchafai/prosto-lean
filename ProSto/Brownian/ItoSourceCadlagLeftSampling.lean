import ProSto.Basics.StableLevyCadlagFiniteCutModulus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Deterministic càdlàg density prerequisite: any convergent left time
sampling recovers a càdlàg path outside an actual countable set of times.
The exceptional set is constructed from the proved finite-cut modulus. -/
open MeasureTheory Set Filter
open scoped Topology
namespace ProSto.Brownian
open ProSto.Basics
noncomputable section

/-- No left-continuity hypothesis is added. A single countable exceptional
set works for every sequence of left sampling times tending to the target. -/
theorem itoSource_cadlag_left_sampling_countable_exception
    (f : StableLevyJ1Time → ℝ) (hf : IsCadlag f) :
    ∃ S : Set StableLevyJ1Time, S.Countable ∧
      ∀ t, t ∉ S → ∀ a : ℕ → StableLevyJ1Time,
        (∀ n, a n ≤ t) → Tendsto a atTop (𝓝 t) →
          Tendsto (fun n => f (a n)) atTop (𝓝 (f t)) := by
  classical
  choose K η hη hmod using fun k : ℕ => stableLevyCadlag_finite_cut_modulus f hf
    (1 / ((k : ℝ)+1)) (by positivity)
  let S : Set StableLevyJ1Time := ⋃ k : ℕ, (K k : Set StableLevyJ1Time)
  refine ⟨S, Set.countable_iUnion (fun k => (K k).finite_toSet.countable), ?_⟩
  intro t ht a ha hlim
  have hnot (k : ℕ) : t ∉ K k := fun h => ht (mem_iUnion.mpr ⟨k,h⟩)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := ((tendsto_order.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2 ε hε).exists
  have hcuts : ∀ᶠ n in atTop, ∀ c ∈ K k, ¬(a n < c ∧ c ≤ t) := by
    apply (K k).eventually_all.mpr
    intro c hc
    by_cases hct : c ≤ t
    · have hne : c ≠ t := by intro he;exact hnot k (he ▸ hc)
      have hlt : c < t := lt_of_le_of_ne hct hne
      filter_upwards [(tendsto_order.mp hlim).1 c hlt] with n hn
      exact fun h => (not_lt.mpr hn.le) h.1
    · exact Filter.Eventually.of_forall (fun _ h => hct h.2)
  filter_upwards [(Metric.tendsto_nhds.mp hlim) (η k) (hη k),hcuts] with n hn hcut
  exact (hmod k (a n) t (ha n) hn hcut).trans hk

/-- Hence left sampling converges at almost every time for any actual time
measure with null singletons. No time-convergence contract on the path. -/
theorem itoSource_cadlag_left_sampling_time_ae
    (μ : Measure StableLevyJ1Time) [NullSingletonClass μ]
    (f : StableLevyJ1Time → ℝ) (hf : IsCadlag f)
    (a : ℕ → StableLevyJ1Time → StableLevyJ1Time)
    (ha : ∀ n t, a n t ≤ t) (hlim : ∀ t, Tendsto (fun n => a n t) atTop (𝓝 t)) :
    ∀ᵐ t ∂μ, Tendsto (fun n => f (a n t)) atTop (𝓝 (f t)) := by
  obtain ⟨S,hS,hprop⟩ := itoSource_cadlag_left_sampling_countable_exception f hf
  have he : ∀ᵐ t ∂μ, t ∉ S := by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using hS.measure_zero (μ := μ)
  filter_upwards [he] with t ht
  exact hprop t ht (fun n => a n t) (fun n => ha n t) (hlim t)

end
end ProSto.Brownian
