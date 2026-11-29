import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic

/-! French archived Brownian strong-law argument, lines 909–922. -/

open Filter
open scoped Topology NNReal

namespace ProSto.Brownian

/-- A sequence of strictly positive times with summable reciprocals escapes to infinity. -/
theorem sparse_positive_times_tendsto_atTop {t : ℕ → ℝ≥0} (ht : ∀ n, 0 < t n)
    (hs : Summable (fun n => 1/(t n : ℝ))) : Tendsto t atTop atTop := by
  have h : Tendsto (fun n => (t n : ℝ)⁻¹) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa [one_div] using hs.tendsto_atTop_zero,
      Eventually.of_forall (fun n => inv_pos.mpr (show 0 < (t n : ℝ) from ht n))⟩
  apply NNReal.tendsto_coe_atTop.mp
  have hh := h.inv_tendsto_nhdsGT_zero
  change Tendsto (fun n => ((t n : ℝ)⁻¹)⁻¹) atTop atTop at hh
  simpa only [inv_inv] using hh

/-- Failure of convergence gives the source's geometric escape witness,
with one fixed strict positive deviation at every selected time. -/
theorem exists_sparse_times_of_not_tendsto {f : ℝ≥0 → ℝ} (h : ¬ Tendsto f atTop (𝓝 0)) :
    ∃ ε > 0, ∃ t : ℕ → ℝ≥0, (∀ n, 2^n < t n ∧ ε < |f (t n)|) ∧
      Summable (fun n => 1/(t n : ℝ)) := by
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨δ,hδ,hbad⟩ := h
  choose t ht hd using fun n : ℕ => hbad ((2 : ℝ≥0)^n+1)
  have hg (n : ℕ) : 2^n < t n := (lt_add_one _).trans_le (ht n)
  refine ⟨δ/2, by positivity, t, fun n => ⟨hg n, ?_⟩, ?_⟩
  · have := hd n
    simp only [Real.dist_eq, sub_zero] at this
    linarith
  · have hs : Summable (fun n : ℕ => (1/(2 : ℝ))^n) := summable_geometric_of_lt_one
        (by norm_num) (by norm_num)
    apply hs.of_nonneg_of_le (fun n => by positivity)
    intro n
    rw [one_div_pow]
    exact (one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hg n)).le

/-- The complete source criterion for every real-valued function on the nonnegative times. -/
theorem tendsto_zero_iff_all_sparse_times (f : ℝ≥0 → ℝ) :
    Tendsto f atTop (𝓝 0) ↔ ∀ t : ℕ → ℝ≥0, (∀ n, 0 < t n) →
      Summable (fun n => 1/(t n : ℝ)) → Tendsto (fun n => f (t n)) atTop (𝓝 0) := by
  refine ⟨fun h t ht hs => h.comp (sparse_positive_times_tendsto_atTop ht hs), fun hall => ?_⟩
  by_contra h
  obtain ⟨ε,hε,t,ht,hs⟩ := exists_sparse_times_of_not_tendsto h
  have hconv := hall t (fun n => lt_trans (by positivity) (ht n).1) hs
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hconv ε hε
  exact ((ht N).2).not_ge (by simpa only [Real.dist_eq, sub_zero] using (hN N le_rfl).le)

end ProSto.Brownian
