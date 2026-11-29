import ProSto.Basics.StableLevyOriginalWalkMarginals
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.Cadlag

/-! The actual prelimit step trajectories are càdlàg for every outcome,
including row zero. This does not supply path regularity of the limit. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevy_floor_step_isCadlag (F : ℕ → ℝ) (n : ℕ) :
    IsCadlag (fun t : ℝ≥0 => F ⌊(n : ℝ)*(t : ℝ)⌋₊) := by
  by_cases hn : n = 0
  · subst n
    simpa only [Nat.cast_zero,zero_mul,Nat.floor_zero] using
      (continuous_const : Continuous (fun _ : ℝ≥0 => F 0)).isCadlag
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let G : ℤ → ℝ := fun k => F k.toNat
  have hG (k : ℤ) : Tendsto G (pure k) (𝓝 (G k)) :=
    tendsto_pure_nhds G k
  constructor
  · intro t
    change Tendsto (fun s : ℝ≥0 => F ⌊(n : ℝ)*(s : ℝ)⌋₊) (𝓝[Ioi t] t)
      (𝓝 (F ⌊(n : ℝ)*(t : ℝ)⌋₊))
    have hmul : Tendsto (fun s : ℝ≥0 => (n : ℝ)*(s : ℝ))
        (𝓝[Ioi t] t) (𝓝[Ici ((n : ℝ)*(t : ℝ))] ((n : ℝ)*(t : ℝ))) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(by fun_prop : Continuous (fun s : ℝ≥0 => (n : ℝ)*(s : ℝ))).continuousWithinAt.tendsto,?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_le_mul_of_nonneg_left (le_of_lt hs) hnR.le
    have hh := (hG _).comp ((tendsto_floor_right_pure_floor _).comp hmul)
    simpa only [Function.comp_def,G,Int.floor_toNat] using hh
  · intro t
    have hmul : Tendsto (fun s : ℝ≥0 => (n : ℝ)*(s : ℝ))
        (𝓝[Iio t] t) (𝓝[Iio ((n : ℝ)*(t : ℝ))] ((n : ℝ)*(t : ℝ))) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(by fun_prop : Continuous (fun s : ℝ≥0 => (n : ℝ)*(s : ℝ))).continuousWithinAt.tendsto,?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_lt_mul_of_pos_left hs hnR
    have hh := (hG _).comp ((tendsto_floor_left_pure_ceil_sub_one _).comp hmul)
    exact ⟨_,by simpa only [Function.comp_def,G,Int.floor_toNat] using hh⟩

theorem stableLevyOriginalWalk_isCadlag {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    IsCadlag (fun t : ℝ≥0 => stableLevyOriginalWalk X μ a n t ω) :=
  stableLevy_floor_step_isCadlag
    (fun k => (∑ j ∈ Finset.range k, X j ω)/a n-(k : ℝ)*stableDomainContinuousCenteringMean μ a n) n

end ProSto.Basics
