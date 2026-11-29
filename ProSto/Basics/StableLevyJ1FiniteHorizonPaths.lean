import ProSto.Basics.StableLevyJ1PathSpace
import ProSto.Basics.StableLevyCylindricalTrajectoryLaws

/-! Actual finite-horizon restrictions of the original step walk and the
constructed Lévy process. Time zero and horizon zero are totalized.
These are paths in the genuine J1 space; measurability for its Borel sigma
algebra and trajectory weak convergence remain separate obligations. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevy_isCadlag_comp_time {f : ℝ≥0 → ℝ} (hf : IsCadlag f)
    (e : StableLevyJ1Time → ℝ≥0) (he : Continuous e) (hs : StrictMono e) : IsCadlag (f ∘ e) := by
  have hr (t : StableLevyJ1Time) : Tendsto e (𝓝[Ioi t] t) (𝓝[Ioi (e t)] (e t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨he.continuousWithinAt.tendsto,
      by filter_upwards [self_mem_nhdsWithin] with s hst; exact hs hst⟩
  have hl (t : StableLevyJ1Time) : Tendsto e (𝓝[Iio t] t) (𝓝[Iio (e t)] (e t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨he.continuousWithinAt.tendsto,
      by filter_upwards [self_mem_nhdsWithin] with s hst; exact hs hst⟩
  constructor
  · intro t
    exact (hf.isRightContinuous (e t)).tendsto.comp (hr t)
  · intro t
    obtain ⟨c,hc⟩ := hf.tendsto_nhdsLT (e t)
    exact ⟨c,hc.comp (hl t)⟩

def stableLevyJ1ScaledTime (T : ℝ≥0) (t : StableLevyJ1Time) : ℝ≥0 := T*⟨t.val,t.property.1⟩

theorem stableLevyJ1ScaledTime_continuous (T : ℝ≥0) : Continuous (stableLevyJ1ScaledTime T) := by
  unfold stableLevyJ1ScaledTime
  fun_prop

theorem stableLevyJ1ScaledTime_strictMono (T : ℝ≥0) (hT : 0 < T) : StrictMono (stableLevyJ1ScaledTime T) := by
  intro s t hst
  exact mul_lt_mul_of_pos_left (show (⟨s.val,s.property.1⟩ : ℝ≥0) < ⟨t.val,t.property.1⟩ from hst) hT

theorem stableLevy_isCadlag_scaled_time {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (T : ℝ≥0) :
    IsCadlag (f ∘ stableLevyJ1ScaledTime T) := by
  by_cases hT : T = 0
  · subst T
    have he : f ∘ stableLevyJ1ScaledTime 0 = (fun _ : StableLevyJ1Time => f 0) := by
      funext t
      change f (stableLevyJ1ScaledTime 0 t) = f 0
      congr 1
      apply NNReal.eq
      change (0 : ℝ)*(t : ℝ) = 0
      ring
    rw [he]
    exact (continuous_const : Continuous (fun _ : StableLevyJ1Time => f 0)).isCadlag
  · exact stableLevy_isCadlag_comp_time hf _ (stableLevyJ1ScaledTime_continuous T)
      (stableLevyJ1ScaledTime_strictMono T (pos_iff_ne_zero.mpr hT))

def stableLevyOriginalJ1Trajectory {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (T : ℝ≥0) (ω : Ω) : StableLevyJ1Path :=
  ⟨(fun t => stableLevyOriginalWalk X μ a n t ω) ∘ stableLevyJ1ScaledTime T,
    stableLevy_isCadlag_scaled_time (stableLevyOriginalWalk_isCadlag X μ a n ω) T⟩

def stableLevyCanonicalJ1Trajectory (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (T : ℝ≥0) (z : ℕ → ℝ) : StableLevyJ1Path :=
  ⟨(fun t => stableLevyCanonicalProcess α p hα hα2 hp0 hp1 t z) ∘ stableLevyJ1ScaledTime T,
    stableLevy_isCadlag_scaled_time (stableLevyCanonicalProcess_isCadlag α p hα hα2 hp0 hp1 z) T⟩

theorem stableLevyOriginalJ1Trajectory_zero_row {Ω : Type*} (X : ℕ → Ω → ℝ)
    (μ : Measure ℝ) (a : ℕ → ℝ) (T : ℝ≥0) (ω : Ω) (t : StableLevyJ1Time) :
    (stableLevyOriginalJ1Trajectory X μ a 0 T ω).val t = 0 :=
  stableLevyOriginalWalk_zero_row X μ a _ ω

end ProSto.Basics
