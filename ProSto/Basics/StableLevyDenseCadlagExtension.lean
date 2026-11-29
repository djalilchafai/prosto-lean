import ProSto.Basics.StableLevyDenseTimeFilters
import Mathlib.Topology.Order.Cadlag

/-! Deterministic càdlàg extension of dense-time data having genuine
finite left/right limits. The stable model supplies those limits by the
preceding derived Fourier and maximal estimates. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyDenseRightExtension (u : ℕ → ℝ≥0) (x : ℕ → ℝ)
    (hr : ∀ t : ℝ≥0, ∃ c : ℝ, Tendsto x (stableLevyRightTimeFilter u t) (𝓝 c))
    (t : ℝ≥0) : ℝ := Classical.choose (hr t)

theorem stableLevyDenseRightExtension_limit (u : ℕ → ℝ≥0) (x : ℕ → ℝ)
    (hr : ∀ t : ℝ≥0, ∃ c : ℝ, Tendsto x (stableLevyRightTimeFilter u t) (𝓝 c))
    (t : ℝ≥0) : Tendsto x (stableLevyRightTimeFilter u t) (𝓝 (stableLevyDenseRightExtension u x hr t)) :=
  Classical.choose_spec (hr t)

theorem stableLevy_right_limit_closed_control (u : ℕ → ℝ≥0) (hu : DenseRange u)
    (x : ℕ → ℝ) (s b : ℝ≥0) (hsb : s < b) (y c ε : ℝ)
    (hy : Tendsto x (stableLevyRightTimeFilter u s) (𝓝 y))
    (hbound : ∀ i, s < u i → u i < b → |x i-c| ≤ ε) : |y-c| ≤ ε := by
  letI := stableLevy_dense_right_time_filter_neBot u hu s
  have hev : ∀ᶠ i in stableLevyRightTimeFilter u s, s < u i ∧ u i < b :=
    (tendsto_comap : Tendsto u (stableLevyRightTimeFilter u s) (𝓝[Ioi s] s)).eventually (Ioo_mem_nhdsGT hsb)
  have hc : IsClosed {v : ℝ | |v-c| ≤ ε} :=
    isClosed_le (by fun_prop : Continuous (fun v : ℝ => |v-c|)) continuous_const
  exact hc.mem_of_tendsto hy (hev.mono (fun i hi => hbound i hi.1 hi.2))

theorem stableLevy_dense_right_extension_isCadlag (u : ℕ → ℝ≥0) (hu : DenseRange u) (x : ℕ → ℝ)
    (hr : ∀ t : ℝ≥0, ∃ c : ℝ, Tendsto x (stableLevyRightTimeFilter u t) (𝓝 c))
    (hl : ∀ t : ℝ≥0, ∃ c : ℝ, Tendsto x (stableLevyLeftTimeFilter u t) (𝓝 c)) :
    IsCadlag (stableLevyDenseRightExtension u x hr) := by
  let y := stableLevyDenseRightExtension u x hr
  have hyr (s : ℝ≥0) : Tendsto x (stableLevyRightTimeFilter u s) (𝓝 (y s)) :=
    stableLevyDenseRightExtension_limit u x hr s
  constructor
  · intro t
    change Tendsto y (𝓝[Ioi t] t) (𝓝 (y t))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨b,htb,hb⟩ := stableLevy_right_limit_neighborhood u x t (y t) (ε/2) (half_pos hε) (hyr t)
    filter_upwards [Ioo_mem_nhdsGT htb] with s hs
    have hc : |y s-y t| ≤ ε/2 := stableLevy_right_limit_closed_control u hu x s b hs.2 (y s) (y t) (ε/2)
      (hyr s) (fun i hsi hib => (hb i (hs.1.trans hsi) hib).le)
    have hdist : dist (y s) (y t) ≤ ε/2 := by simpa only [Real.dist_eq] using hc
    exact hdist.trans_lt (half_lt_self hε)
  · intro t
    by_cases ht : t = 0
    · subst t
      refine ⟨0,?_⟩
      have he : Iio (0 : ℝ≥0) = ∅ := by ext s;simp
      simp only [he,nhdsWithin_empty]
      exact tendsto_bot
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
      obtain ⟨c,hc⟩ := hl t
      refine ⟨c,Metric.tendsto_nhds.mpr ?_⟩
      intro ε hε
      obtain ⟨a,hat,ha⟩ := stableLevy_left_limit_neighborhood u x t htpos c (ε/2) (half_pos hε) hc
      filter_upwards [Ioo_mem_nhdsLT hat] with s hs
      have hclose : |y s-c| ≤ ε/2 := stableLevy_right_limit_closed_control u hu x s t hs.2 (y s) c (ε/2)
        (hyr s) (fun i hsi hit => (ha i (hs.1.trans hsi) hit).le)
      have hdist : dist (y s) c ≤ ε/2 := by simpa only [Real.dist_eq] using hclose
      exact hdist.trans_lt (half_lt_self hε)

end ProSto.Basics
