import ProSto.Brownian.ItoSourceCadlagLeftSamplingL2
import Mathlib.MeasureTheory.Function.Floor

/-! Actual measurable dyadic left time clocks on the compact unit interval.
Bounds, convergence and resulting càdlàg L2 time approximation are derived. -/
open MeasureTheory Set Filter
open scoped Topology
namespace ProSto.Brownian
open ProSto.Basics
noncomputable section

private lemma itoSourceUnitLower_mem (n : ℕ) (t : StableLevyJ1Time) :
    (Nat.floor ((2 : ℝ)^n * (t : ℝ)) : ℝ) / (2 : ℝ)^n ∈ Icc (0 : ℝ) 1 := by
  have hM : 0 < (2 : ℝ)^n := by positivity
  refine ⟨div_nonneg (Nat.cast_nonneg _) hM.le, ?_⟩
  apply (div_le_iff₀ hM).mpr
  have hlo := Nat.floor_le (mul_nonneg hM.le t.property.1)
  have hhi := mul_le_mul_of_nonneg_left t.property.2 hM.le
  nlinarith

def itoSourceUnitDyadicLower (n : ℕ) (t : StableLevyJ1Time) : StableLevyJ1Time :=
  ⟨(Nat.floor ((2 : ℝ)^n * (t : ℝ)) : ℝ) / (2 : ℝ)^n, itoSourceUnitLower_mem n t⟩

lemma itoSourceUnitDyadicLower_bounds (n : ℕ) (t : StableLevyJ1Time) :
    itoSourceUnitDyadicLower n t ≤ t ∧ dist (itoSourceUnitDyadicLower n t) t < 1/(2 : ℝ)^n := by
  have hM : 0 < (2 : ℝ)^n := by positivity
  have hlo := Nat.floor_le (mul_nonneg hM.le t.property.1)
  have hhi := Nat.lt_floor_add_one ((2 : ℝ)^n * (t : ℝ))
  have hle : itoSourceUnitDyadicLower n t ≤ t :=
    (div_le_iff₀ hM).mpr (by nlinarith)
  refine ⟨hle, ?_⟩
  rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (show
    ((itoSourceUnitDyadicLower n t : StableLevyJ1Time) : ℝ) ≤ (t : ℝ) from hle))]
  change -((Nat.floor ((2 : ℝ)^n * (t : ℝ)) : ℝ) / (2 : ℝ)^n - (t : ℝ)) < 1/(2 : ℝ)^n
  apply (lt_div_iff₀ hM).mpr
  have he : (-((Nat.floor ((2 : ℝ)^n * (t : ℝ)) : ℝ)/(2 : ℝ)^n-(t : ℝ)))*(2 : ℝ)^n =
      (2 : ℝ)^n*(t : ℝ)-(Nat.floor ((2 : ℝ)^n*(t : ℝ)) : ℝ) := by
    field_simp
    ring
  rw [he]
  linarith

lemma itoSourceUnitDyadicLower_measurable (n : ℕ) : Measurable (itoSourceUnitDyadicLower n) := by
  have hk : Measurable (fun t : StableLevyJ1Time => Nat.floor ((2 : ℝ)^n * (t : ℝ))) :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_subtype_coe)
  have hm : Measurable (fun t : StableLevyJ1Time =>
      (Nat.floor ((2 : ℝ)^n * (t : ℝ)) : ℝ)/(2 : ℝ)^n) :=
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hk).div_const _
  exact hm.subtype_mk

lemma itoSourceUnitDyadicLower_tendsto (t : StableLevyJ1Time) :
    Tendsto (fun n => itoSourceUnitDyadicLower n t) atTop (𝓝 t) := by
  have hmesh : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp hmesh).2 ε hε] with n hn
  have hb : dist (itoSourceUnitDyadicLower n t) t < (1/2 : ℝ)^n := by
    simpa only [one_div_pow] using (itoSourceUnitDyadicLower_bounds n t).2
  exact hb.trans hn

/-- Genuine dyadic L2 time approximation, including n=0 and terminal time
in the clocks. The countable path-jump exception is derived, not supplied. -/
theorem itoSource_cadlag_unit_dyadic_L2
    (μ : Measure StableLevyJ1Time) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (f : StableLevyJ1Time → ℝ) (hf : IsCadlag f) (hmf : Measurable f) :
    Tendsto (fun n => eLpNorm ((f ∘ itoSourceUnitDyadicLower n) - f) 2 μ) atTop (𝓝 0) :=
  itoSource_cadlag_left_sampling_L2 μ f hf hmf itoSourceUnitDyadicLower
    itoSourceUnitDyadicLower_measurable (fun n t => (itoSourceUnitDyadicLower_bounds n t).1)
    itoSourceUnitDyadicLower_tendsto

end
end ProSto.Brownian
