import ProSto.Basics.UniformFairBitsModels
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecificLimits.Normed

/-! An intermediate uniqueness lemma for the genuine binary-splitting law.
The actual fair-bit model must derive this splitting identity before using it. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Basics

def uniformBinaryTransform (ν : Measure ℝ) : Measure ℝ :=
  (1/2:ℝ≥0∞) • ν.map (fun x => x/2) +
  (1/2:ℝ≥0∞) • ν.map (fun x => (1+x)/2)

theorem uniformBinaryTransform_Iic (ν : Measure ℝ) (x : ℝ) :
    uniformBinaryTransform ν (Iic x) =
      (1/2:ℝ≥0∞)*ν (Iic (2*x))+(1/2:ℝ≥0∞)*ν (Iic (2*x-1)) := by
  unfold uniformBinaryTransform
  rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  congr 2
  · congr 1
    ext y
    change y/2≤x ↔ y≤2*x
    constructor <;> intro h <;> linarith
  · congr 1
    ext y
    change (1+y)/2≤x ↔ y≤2*x-1
    constructor <;> intro h <;> linarith

theorem uniformBinaryLaw_below_zero (ν : Measure ℝ)
    (hs : ∀ᵐ y ∂ν, y ∈ Icc (0:ℝ) 1) (x : ℝ) (hx : x<0) : ν (Iic x)=0 := by
  have hz : ν (Icc (0:ℝ) 1)ᶜ=0 := ae_iff.mp hs
  apply measure_mono_null _ hz
  intro y hy
  change ¬ (0≤y ∧ y≤1)
  change y≤x at hy
  intro h
  linarith [h.1]

theorem uniformBinaryLaw_above_one (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ y ∂ν, y ∈ Icc (0:ℝ) 1) (x : ℝ) (hx : 1≤x) : ν (Iic x)=1 := by
  apply (mem_ae_iff_prob_eq_one measurableSet_Iic).mp
  exact hs.mono (fun y hy => hy.2.trans hx)

theorem uniformBinaryLaw_cdf_recursion (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hfix : ν=uniformBinaryTransform ν) (x : ℝ) :
    ν.real (Iic x)=(1/2:ℝ)*ν.real (Iic (2*x))+(1/2:ℝ)*ν.real (Iic (2*x-1)) := by
  have he : ν (Iic x)=(1/2:ℝ≥0∞)*ν (Iic (2*x))+(1/2:ℝ≥0∞)*ν (Iic (2*x-1)) := by
    calc
      _ = uniformBinaryTransform ν (Iic x) := congrArg (fun m : Measure ℝ => m (Iic x)) hfix
      _ = _ := uniformBinaryTransform_Iic ν x
  change (ν (Iic x)).toReal=(1/2:ℝ)*(ν (Iic (2*x))).toReal+(1/2:ℝ)*(ν (Iic (2*x-1))).toReal
  rw [he,ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul]
  norm_num

theorem uniformBinaryLaw_cdf_error_step (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ y ∂ν, y ∈ Icc (0:ℝ) 1) (hfix : ν=uniformBinaryTransform ν)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ y ∈ Icc (0:ℝ) 1, ν.real (Iic x)-x=(1/2:ℝ)*(ν.real (Iic y)-y) := by
  have hr := uniformBinaryLaw_cdf_recursion ν hfix x
  by_cases hh : x<1/2
  · refine ⟨2*x,⟨by linarith [hx.1],by linarith⟩,?_⟩
    have hz : ν.real (Iic (2*x-1))=0 := by
      rw [measureReal_def,uniformBinaryLaw_below_zero ν hs _ (by linarith),ENNReal.toReal_zero]
    rw [hz] at hr
    linarith
  · refine ⟨2*x-1,⟨by linarith,by linarith [hx.2]⟩,?_⟩
    have ho : ν.real (Iic (2*x))=1 := by
      rw [measureReal_def,uniformBinaryLaw_above_one ν hs _ (by linarith),ENNReal.toReal_one]
    rw [ho] at hr
    linarith

theorem uniformBinaryLaw_cdf_error_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ y ∂ν, y ∈ Icc (0:ℝ) 1) (hfix : ν=uniformBinaryTransform ν) :
    ∀ n : ℕ, ∀ x ∈ Icc (0:ℝ) 1, |ν.real (Iic x)-x|≤(1/2:ℝ)^n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero,abs_le]
    have hlo : 0≤ν.real (Iic x) := measureReal_nonneg
    have hhi : ν.real (Iic x)≤1 := measureReal_le_one
    constructor <;> linarith [hx.1,hx.2]
  | succ n ih =>
    intro x hx
    obtain ⟨y,hy,he⟩ := uniformBinaryLaw_cdf_error_step ν hs hfix x hx
    calc
      _ = (1/2:ℝ)*|ν.real (Iic y)-y| := by rw [he,abs_mul]; norm_num
      _ ≤ (1/2:ℝ)*(1/2)^n := mul_le_mul_of_nonneg_left (ih y hy) (by norm_num)
      _ = _ := by rw [pow_succ]; ring

theorem uniformBinaryLaw_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ y ∂ν, y ∈ Icc (0:ℝ) 1) (hfix : ν=uniformBinaryTransform ν)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ν.real (Iic x)=x := by
  have hb := uniformBinaryLaw_cdf_error_bound ν hs hfix
  have hzero : |ν.real (Iic x)-x|≤0 :=
    ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1)) (Filter.Eventually.of_forall (fun n => hb n x hx))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))

theorem uniformBinaryLaw_unique (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hs : ∀ᵐ y ∂ν, y ∈ Icc (0:ℝ) 1) (hfix : ν=uniformBinaryTransform ν) :
    ν=uniformUnitLaw := by
  apply Measure.ext_of_Iic
  intro x
  by_cases hx0 : x<0
  · rw [uniformBinaryLaw_below_zero ν hs x hx0,uniformUnitLaw_Iic]
    rw [min_eq_left (by linarith : x≤1)]
    simp [ENNReal.ofReal_eq_zero.mpr hx0.le]
  · by_cases hx1 : 1≤x
    · rw [uniformBinaryLaw_above_one ν hs x hx1,uniformUnitLaw_Iic,min_eq_right hx1]
      norm_num
    · apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (measure_ne_top uniformUnitLaw _)).mp
      change ν.real (Iic x)=(uniformUnitLaw (Iic x)).toReal
      rw [uniformBinaryLaw_cdf ν hs hfix x ⟨le_of_not_gt hx0,le_of_not_ge hx1⟩,
        uniformUnitLaw_Iic,min_eq_left (le_of_not_ge hx1),ENNReal.toReal_ofReal (le_of_not_gt hx0)]

end ProSto.Basics
