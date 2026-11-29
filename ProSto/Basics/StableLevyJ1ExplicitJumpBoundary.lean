import ProSto.Basics.StableLevyJ1BorelContinuousPaths

/-! An actual single-jump path is càdlàg and cannot be a J1 limit of
continuous trajectories, including the original printed polygonal ones.
This is a deterministic topology counterexample, not a substitute for
proving the stable law's own jump behavior or the corrected M1 limit. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyJ1CutJump (r : StableLevyJ1Time) (t : StableLevyJ1Time) : ℝ :=
  if t < r then 0 else 1

theorem stableLevyJ1CutJump_left (r : StableLevyJ1Time) :
    Tendsto (stableLevyJ1CutJump r) (𝓝[Iio r] r) (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s < r at hs
  simp only [stableLevyJ1CutJump,ite_eq_left hs]

theorem stableLevyJ1CutJump_isCadlag (r : StableLevyJ1Time) : IsCadlag (stableLevyJ1CutJump r) := by
  constructor
  · intro t
    change Tendsto (stableLevyJ1CutJump r) (𝓝[Ioi t] t) (𝓝 (stableLevyJ1CutJump r t))
    by_cases ht : t < r
    · apply tendsto_const_nhds.congr'
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s hs
      change s < r at hs
      simp only [stableLevyJ1CutJump,ite_eq_left ht,ite_eq_left hs]
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      change t < s at hs
      have hsr : ¬s < r := not_lt.mpr ((not_lt.mp ht).trans hs.le)
      simp only [stableLevyJ1CutJump,ite_eq_right ht,ite_eq_right hsr]
  · intro t
    by_cases ht : t ≤ r
    · refine ⟨0,?_⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      change s < t at hs
      simp only [stableLevyJ1CutJump,ite_eq_left (hs.trans_le ht)]
    · refine ⟨1,?_⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge ht))] with s hs
      change r < s at hs
      simp only [stableLevyJ1CutJump,ite_eq_right (not_lt.mpr hs.le)]

def stableLevyJ1JumpPath (r : StableLevyJ1Time) : StableLevyJ1Path :=
  ⟨stableLevyJ1CutJump r,stableLevyJ1CutJump_isCadlag r⟩

theorem stableLevyJ1CutJump_not_continuous (r : StableLevyJ1Time) (hr : 0 < r) :
    ¬Continuous (stableLevyJ1CutJump r) := by
  intro h
  letI := nhdsLT_neBot_of_exists_lt (show ∃ s : StableLevyJ1Time, s < r from ⟨0,hr⟩)
  have hz := stableLevyJ1CutJump_left r
  have ho : Tendsto (stableLevyJ1CutJump r) (𝓝[Iio r] r) (𝓝 (1 : ℝ)) := by
    have hc : ContinuousWithinAt (stableLevyJ1CutJump r) (Iio r) r := h.continuousAt.continuousWithinAt
    simpa only [stableLevyJ1CutJump,lt_self_iff_false,ite_false] using hc.tendsto
  have he : (0 : ℝ) = 1 := tendsto_nhds_unique hz ho
  norm_num at he

theorem stableLevyJ1_no_continuous_to_jump (x : ℕ → StableLevyJ1Path)
    (hx : ∀ n, Continuous (x n).val) (r : StableLevyJ1Time) (hr : 0 < r) :
    ¬Tendsto x atTop (𝓝 (stableLevyJ1JumpPath r)) := by
  intro h
  exact stableLevyJ1CutJump_not_continuous r hr (stableLevyJ1_limit_of_continuous x _ hx h)

theorem stableLevyOriginalPolygonal_no_J1_single_jump {Ω : Type*} (X : ℕ → Ω → ℝ)
    (μ : Measure ℝ) (a : ℕ → ℝ) (T : ℝ≥0) (ω : Ω) (r : StableLevyJ1Time) (hr : 0 < r) :
    ¬Tendsto (fun n => stableLevyOriginalPolygonalJ1Trajectory X μ a n T ω)
      atTop (𝓝 (stableLevyJ1JumpPath r)) :=
  stableLevyJ1_no_continuous_to_jump _
    (fun n => (stableLevyOriginalPolygonalHorizonPath X μ a n T ω).continuous) r hr

end ProSto.Basics
