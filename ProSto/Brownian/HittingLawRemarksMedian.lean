import ProSto.Brownian.HittingLawRemarksScaling
import ProSto.Brownian.HittingLawRemarksGaussianCDFDerivative

/-! Actual existence, uniqueness and square-level scaling of the hitting
median; no median, quantile or atomlessness contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian

theorem hittingLawIsMedian_iff_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (m : ℝ) : hittingLawIsMedian μ m ↔ cdf μ m=(1/2:ℝ) := by
  have hh (S : Set ℝ) : (1/2:ℝ≥0∞) ≤ μ S ↔ (1/2:ℝ) ≤ μ.real S := by
    constructor
    · intro h
      have h' := ENNReal.toReal_mono (measure_ne_top μ S) h
      norm_num [measureReal_def] at h' ⊢
      simpa only [one_div] using h'
    · intro h
      have h' := ENNReal.ofReal_le_ofReal h
      norm_num [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ S),
        ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)] at h'
      simpa only [one_div] using h'
  have hr : μ.real (Ici m)=1-cdf μ m := by
    have he := measureReal_compl (μ := μ) (s := Iio m) measurableSet_Iio
    rw [compl_Iio,probReal_univ,measureReal_congr (Iio_ae_eq_Iic (μ := μ)),← cdf_eq_real] at he
    exact he
  rw [hittingLawIsMedian,hh,hh,← cdf_eq_real,hr]
  constructor
  · intro h
    linarith [h.1,h.2]
  · intro h
    constructor <;> linarith

theorem levyGaussianInverseLaw_no_atoms (a : ℝ) (ha : a≠0) :
    NullSingletonClass (levyGaussianInverseLaw a) := by
  unfold levyGaussianInverseLaw
  rw [gaussianInverseSquare_map_eq_levyDensity ha]
  infer_instance

theorem hittingGaussian_positive_quartile : ∃ r : ℝ, 0 < r ∧ cdf (gaussianReal 0 1) r=(3/4:ℝ) := by
  have htop := (tendsto_cdf_atTop (gaussianReal 0 1)).eventually
    (lt_mem_nhds (by norm_num : (3/4:ℝ) < 1))
  obtain ⟨t,ht,ht0⟩ := (htop.and (eventually_ge_atTop (0:ℝ))).exists
  have hc : Continuous (cdf (gaussianReal 0 1)) := continuous_iff_continuousAt.mpr
    (fun t => (hittingGaussian_cdf_hasDerivAt t).continuousAt)
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc ht0 hc.continuousOn
    (show (3/4:ℝ)∈Icc (cdf (gaussianReal 0 1) 0) (cdf (gaussianReal 0 1) t) from by
      rw [levyGaussian_cdf_zero];constructor  <;> linarith)
  refine ⟨r,?_,he⟩
  by_contra hn
  have hz : r=0 := le_antisymm (le_of_not_gt hn) hr.1
  rw [hz,levyGaussian_cdf_zero] at he
  norm_num at he

theorem levyGaussianInverseLaw_one_median_exists :
    ∃ m : ℝ, 0 < m ∧ hittingLawIsMedian (levyGaussianInverseLaw 1) m := by
  obtain ⟨r,hr,he⟩ := hittingGaussian_positive_quartile
  let m : ℝ := (1/r)^2
  have hm : 0 < m := sq_pos_of_pos (one_div_pos.mpr hr)
  let : NullSingletonClass (levyGaussianInverseLaw 1) := levyGaussianInverseLaw_no_atoms 1 (by norm_num)
  refine ⟨m,hm,(hittingLawIsMedian_iff_cdf _ m).mpr ?_⟩
  rw [levyGaussianInverseLaw_cdf_positive 1 m (by norm_num) hm]
  have hs : |(1:ℝ)|/Real.sqrt m=r := by
    dsimp [m]
    rw [Real.sqrt_sq_eq_abs,abs_of_pos (one_div_pos.mpr hr)]
    simp
  rw [hs,he]
  norm_num

theorem levyGaussianInverseLaw_cdf_strictMono_positive :
    StrictMonoOn (cdf (levyGaussianInverseLaw 1)) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have hs := Real.sqrt_lt_sqrt hx.le hxy
  have hh : |(1:ℝ)|/Real.sqrt y  <  |(1:ℝ)|/Real.sqrt x := by
    simpa using one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr hx) hs
  have hf := hittingGaussian_cdf_strictMono hh
  rw [levyGaussianInverseLaw_cdf_positive 1 x (by norm_num) hx,
    levyGaussianInverseLaw_cdf_positive 1 y (by norm_num) hy]
  linarith

theorem levyGaussianInverseLaw_one_median_unique (m n : ℝ)
    (hm : hittingLawIsMedian (levyGaussianInverseLaw 1) m)
    (hn : hittingLawIsMedian (levyGaussianInverseLaw 1) n) : m=n := by
  let : NullSingletonClass (levyGaussianInverseLaw 1) := levyGaussianInverseLaw_no_atoms 1 (by norm_num)
  have hmc := (hittingLawIsMedian_iff_cdf _ m).mp hm
  have hnc := (hittingLawIsMedian_iff_cdf _ n).mp hn
  have pos (t : ℝ) (h : cdf (levyGaussianInverseLaw 1) t=(1/2:ℝ)) : 0 < t := by
    by_contra ht
    rw [levyGaussianInverseLaw_cdf_nonpositive 1 t (by norm_num) (le_of_not_gt ht)] at h
    norm_num at h
  apply levyGaussianInverseLaw_cdf_strictMono_positive.injOn (pos m hmc) (pos n hnc)
  rw [hmc,hnc]

theorem levyGaussianInverseLaw_median_square_scaling :
    ∃ m₁ : ℝ, 0 < m₁ ∧ ∀ a : ℝ, a≠0 → ∀ m : ℝ,
      hittingLawIsMedian (levyGaussianInverseLaw a) m ↔ m=a^2*m₁ := by
  obtain ⟨m₁,hmpos,hm⟩ := levyGaussianInverseLaw_one_median_exists
  refine ⟨m₁,hmpos,?_⟩
  intro a ha m
  have hs := levyGaussianInverseLaw_median_scaling a (m/a^2) ha
  have he : a^2*(m/a^2)=m := by field_simp
  rw [he] at hs
  constructor
  · intro h
    have hu := levyGaussianInverseLaw_one_median_unique (m/a^2) m₁ (hs.mp h) hm
    rw [← hu,he]
  · intro h
    rw [h]
    exact (levyGaussianInverseLaw_median_scaling a m₁ ha).mpr hm

end ProSto.Brownian
