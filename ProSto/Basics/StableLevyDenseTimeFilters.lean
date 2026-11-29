import ProSto.Basics.StableLevyLeftFourierLimits

/-! Nonvacuity of actual one-sided dense-time filters and explicit
neighborhood control of their finite real limits. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_dense_right_time_filter_neBot (u : ℕ → ℝ≥0) (hu : DenseRange u) (t : ℝ≥0) :
    NeBot (stableLevyRightTimeFilter u t) := by
  apply Filter.comap_neBot
  intro S hS
  obtain ⟨b,htb,hbS⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hS
  obtain ⟨x,⟨i,rfl⟩,hxi⟩ := (hu : Dense (Set.range u)).exists_between htb
  exact ⟨i,hbS hxi⟩

theorem stableLevy_dense_left_time_filter_neBot (u : ℕ → ℝ≥0) (hu : DenseRange u)
    (t : ℝ≥0) (ht : 0 < t) : NeBot (stableLevyLeftTimeFilter u t) := by
  apply Filter.comap_neBot
  intro S hS
  obtain ⟨a,hat,haS⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).mp hS
  obtain ⟨x,⟨i,rfl⟩,hxi⟩ := (hu : Dense (Set.range u)).exists_between hat
  exact ⟨i,haS hxi⟩

theorem stableLevy_right_limit_neighborhood (u : ℕ → ℝ≥0) (x : ℕ → ℝ) (t : ℝ≥0) (c ε : ℝ)
    (hε : 0 < ε) (hx : Tendsto x (stableLevyRightTimeFilter u t) (𝓝 c)) :
    ∃ b : ℝ≥0, t < b ∧ ∀ i, t < u i → u i < b → |x i-c| < ε := by
  have hh := hx.eventually (Metric.ball_mem_nhds c hε)
  obtain ⟨S,hS,hsub⟩ := Filter.mem_comap.mp hh
  obtain ⟨b,htb,hbS⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hS
  refine ⟨b,htb,fun i hti hib => ?_⟩
  have hi := hsub (hbS ⟨hti,hib⟩)
  change dist (x i) c < ε at hi
  simpa only [Real.dist_eq] using hi

theorem stableLevy_left_limit_neighborhood (u : ℕ → ℝ≥0) (x : ℕ → ℝ) (t : ℝ≥0) (ht : 0 < t)
    (c ε : ℝ) (hε : 0 < ε) (hx : Tendsto x (stableLevyLeftTimeFilter u t) (𝓝 c)) :
    ∃ a : ℝ≥0, a < t ∧ ∀ i, a < u i → u i < t → |x i-c| < ε := by
  have hh := hx.eventually (Metric.ball_mem_nhds c hε)
  obtain ⟨S,hS,hsub⟩ := Filter.mem_comap.mp hh
  obtain ⟨a,hat,haS⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).mp hS
  refine ⟨a,hat,fun i hai hit => ?_⟩
  have hi := hsub (haS ⟨hai,hit⟩)
  change dist (x i) c < ε at hi
  simpa only [Real.dist_eq] using hi

end ProSto.Basics
