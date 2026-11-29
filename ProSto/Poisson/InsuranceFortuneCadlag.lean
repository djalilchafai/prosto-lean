import ProSto.Poisson.InsuranceFortuneTrajectoriesFullSourceTheorem
import Mathlib.Topology.Order.Cadlag
/-! Exam367–368: actual global cadlag paths, including left limits between arrivals and the0 boundary. The literal unconditional downward-jump wording remains subject to the signed-claim qualification373–376; no resolution of that entire composite occurrence is claimed here.
Unimported continuation pending distinct source/code review. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
namespace ProSto.Poisson

theorem insuranceFortune_leftLimit_everywhere (w X : ℕ → ℝ) (c p : ℝ)
    (hw : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) (t : ℝ≥0) :
    ∃ l : ℝ, Tendsto (insuranceRuinFortune w X c p) (𝓝[Iio t] t) (𝓝 l) := by
  let n := sourcePoissonCount w t
  have hb := (sourcePoissonCount_eq_iff_bracket w t t.prop hw hu n).mp rfl
  by_cases hs : sourcePoissonArrival w n < (t:ℝ)
  · have hU : ∀ᶠ u : ℝ≥0 in 𝓝 t,
        sourcePoissonArrival w n < (u:ℝ) ∧ (u:ℝ) < sourcePoissonArrival w (n+1) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hs hb.2)
    have he : (fun u : ℝ≥0 => c+p*(u:ℝ)-∑ i ∈ Finset.range n, X i)
        =ᶠ[𝓝[Iio t] t] insuranceRuinFortune w X c p := by
      filter_upwards [nhdsWithin_le_nhds hU] with u hu'
      exact (insuranceFortune_affine_cell w X c p hw hu n u ⟨hu'.1.le,hu'.2⟩).symm
    have hc : Continuous (fun u : ℝ≥0 => c+p*(u:ℝ)-∑ i ∈ Finset.range n, X i) := by fun_prop
    exact ⟨_, hc.continuousWithinAt.tendsto.congr' he⟩
  · have ht : (t:ℝ) = sourcePoissonArrival w n := le_antisymm (not_lt.mp hs) hb.1
    by_cases hn : n = 0
    · have ht0 : t = 0 := by
        apply Subtype.ext
        simpa [hn, sourcePoissonArrival] using ht
      subst t
      exact ⟨0, by simp⟩
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
      let T : ℝ≥0 := ⟨sourcePoissonArrival w (k+1), Finset.sum_nonneg (fun i _ => (hw i).le)⟩
      have he : t = T := by
        apply Subtype.ext
        change (t:ℝ) = sourcePoissonArrival w (k+1)
        simpa only [hk] using ht
      rw [he]
      exact ⟨_, insuranceFortune_leftLimit_at_arrival w X c p hw hu k⟩

theorem insuranceFortune_isCadlag (w X : ℕ → ℝ) (c p : ℝ)
    (hw : ∀ i, 0 < w i)
    (hu : ∀ x : ℝ, ∃ n, x < sourcePoissonArrival w n) :
    IsCadlag (insuranceRuinFortune w X c p) where
  isRightContinuous t := (insuranceFortune_rightContinuous w X c p hw hu t).mono Ioi_subset_Ici_self
  tendsto_nhdsLT t := insuranceFortune_leftLimit_everywhere w X c p hw hu t

theorem insuranceFortune_isCadlag_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    ∀ᵐ ω ∂P, IsCadlag (insuranceRuinFortune (fun i => E i ω) (fun i => X i ω) capital premium) := by
  filter_upwards [sourcePoisson_clock_good_ae P E rate h.rate_pos h.wait_law h.wait_independent] with ω hω
  exact insuranceFortune_isCadlag _ _ _ _ hω.1 hω.2

end ProSto.Poisson
