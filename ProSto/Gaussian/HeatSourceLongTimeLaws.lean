import ProSto.Gaussian.HeatSourceSetIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Actual long-time dispersion and conditional uniform heat laws

Source `chaleur` (ii): the source numerator/denominator DCT is applied to
restricted Lebesgue measure. Dispersion explicitly needs positive dimension;
conditional uniformity is valid also in dimension zero. The unqualified
zero-dimensional dispersion clause has a separate counterexample.
-/
open MeasureTheory ProbabilityTheory Filter Topology Classical
open scoped ENNReal NNReal BoundedContinuousFunction
noncomputable section
namespace ProSto.Gaussian

/-- Literal conditioning on the spatial event I, with the usual null-event
zero-measure convention. Positivity is proved for every positive time. -/
def sourceHeatConditionalLaw (n : ℕ) (t : ℝ≥0)
    (I : Set (EuclideanSpace ℝ (Fin n))) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (sourceHeatLaw n t I)⁻¹ • (sourceHeatLaw n t).restrict I

def sourceHeatUniformLaw (n : ℕ) (I : Set (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) := (volume I)⁻¹ • volume.restrict I

theorem sourceHeatProfile_integrable (n : ℕ) (t : ℝ≥0)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] :
    Integrable (sourceHeatProfile n t) μ := by
  apply (integrable_const (1 : ℝ)).mono'
    (sourceHeatProfile_continuous n t).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (sourceHeatProfile_bounds n t x).1]
    exact (sourceHeatProfile_bounds n t x).2

theorem sourceHeatProfile_integral_pos (n : ℕ) (t : ℝ≥0)
    (I : Set (EuclideanSpace ℝ (Fin n))) (hb : Bornology.IsBounded I)
    (hpos : volume I ≠ 0) : 0 < ∫ x in I, sourceHeatProfile n t x := by
  let : IsFiniteMeasure (volume.restrict I) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  let : NeZero (volume.restrict I) := ⟨by
    intro hz
    have hh := congrArg (fun ρ : Measure (EuclideanSpace ℝ (Fin n)) => ρ Set.univ) hz
    rw [Measure.restrict_apply_univ] at hh
    exact hpos (by simpa only [Measure.coe_zero, Pi.zero_apply] using hh)⟩
  exact integral_exp_pos (sourceHeatProfile_integrable n t (volume.restrict I))

/-- Positive volume gives a nonnull conditioning event at every positive
heat time, derived from the strictly positive Gaussian density. -/
theorem sourceHeatLaw_setMass_pos (n : ℕ) (t : ℝ≥0) (ht : 0 < t)
    (I : Set (EuclideanSpace ℝ (Fin n))) (hm : MeasurableSet I)
    (hb : Bornology.IsBounded I) (hpos : volume I ≠ 0) :
    0 < (sourceHeatLaw n t I).toReal := by
  rw [sourceHeatLaw_setMass n t ht I hm]
  exact mul_pos (sourceHeatPrefactor_pos n t ht)
    (sourceHeatProfile_integral_pos n t I hb hpos)

theorem sourceHeatConditionalLaw_probability (n : ℕ) (t : ℝ≥0) (ht : 0 < t)
    (I : Set (EuclideanSpace ℝ (Fin n))) (hm : MeasurableSet I)
    (hb : Bornology.IsBounded I) (hpos : volume I ≠ 0) :
    IsProbabilityMeasure (sourceHeatConditionalLaw n t I) := by
  have hp : sourceHeatLaw n t I ≠ 0 := by
    intro hz
    have hh := sourceHeatLaw_setMass_pos n t ht I hm hb hpos
    rw [hz, ENNReal.toReal_zero] at hh
    exact (lt_irrefl 0) hh
  constructor
  rw [sourceHeatConditionalLaw, Measure.smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel hp (measure_ne_top _ _)]

theorem sourceHeatUniformLaw_probability (n : ℕ)
    (I : Set (EuclideanSpace ℝ (Fin n))) (hb : Bornology.IsBounded I)
    (hpos : volume I ≠ 0) : IsProbabilityMeasure (sourceHeatUniformLaw n I) := by
  constructor
  rw [sourceHeatUniformLaw, Measure.smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel hpos hb.measure_lt_top.ne]

theorem sourceHeatConditionalLaw_integral (n : ℕ) (t : ℝ≥0) (ht : 0 < t)
    (I : Set (EuclideanSpace ℝ (Fin n))) (hm : MeasurableSet I)
    (hb : Bornology.IsBounded I) (hpos : volume I ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ x, f x ∂sourceHeatConditionalLaw n t I) =
      (∫ x in I, sourceHeatProfile n t x * f x) /
        (∫ x in I, sourceHeatProfile n t x) := by
  rw [sourceHeatConditionalLaw, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    sourceHeatLaw_setIntegral n t ht I hm f, sourceHeatLaw_setMass n t ht I hm]
  have ha := (sourceHeatPrefactor_pos n t ht).ne'
  have hd := (sourceHeatProfile_integral_pos n t I hb hpos).ne'
  field_simp

/-- The source's conditional weak law, stated by every bounded continuous
real test, with the actual conditional measure and normalized Lebesgue law. -/
theorem sourceHeatConditionalLaw_tendsto_uniform (n : ℕ)
    (I : Set (EuclideanSpace ℝ (Fin n))) (hm : MeasurableSet I)
    (hb : Bornology.IsBounded I) (hpos : volume I ≠ 0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun t : ℝ≥0 => ∫ x, f x ∂sourceHeatConditionalLaw n t I) atTop
      (𝓝 (∫ x, f x ∂sourceHeatUniformLaw n I)) := by
  let : IsFiniteMeasure (volume.restrict I) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  have hn := sourceHeatProfile_integral_tendsto n (volume.restrict I) f hf C hC
  have hd := sourceHeatProfile_integral_tendsto n (volume.restrict I)
    (fun _ => (1 : ℝ)) continuous_const 1 (by intro x; norm_num)
  simp only [one_mul, integral_const, Measure.real_def, Measure.restrict_apply_univ,
    smul_eq_mul, mul_one] at hd
  have hp : (volume I).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hpos, hb.measure_lt_top.ne⟩
  have hh := hn.div hd hp
  have he : ∀ᶠ t : ℝ≥0 in atTop,
      (∫ x, f x ∂sourceHeatConditionalLaw n t I) =
        (∫ x in I, f x * sourceHeatProfile n t x) / ∫ x in I, sourceHeatProfile n t x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    rw [sourceHeatConditionalLaw_integral n t ht I hm hb hpos]
    simp_rw [mul_comm]
  have hlim : (∫ x, f x ∂sourceHeatUniformLaw n I) =
      (∫ x in I, f x) / (volume I).toReal := by
    rw [sourceHeatUniformLaw, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    ring
  rw [hlim]
  exact hh.congr' (Filter.EventuallyEq.symm he)

/-- Positive-dimensional mass dispersion, with the original bounded-set
hypothesis and no additional integrability or density contract. -/
theorem sourceHeatLaw_longTime_mass (n : ℕ) (hn : 0 < n)
    (I : Set (EuclideanSpace ℝ (Fin n))) (hm : MeasurableSet I)
    (hb : Bornology.IsBounded I) :
    Tendsto (fun t : ℝ≥0 => (sourceHeatLaw n t I).toReal) atTop (𝓝 0) := by
  let : IsFiniteMeasure (volume.restrict I) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hb.measure_lt_top⟩
  have hden := sourceHeatProfile_integral_tendsto n (volume.restrict I)
    (fun _ => (1 : ℝ)) continuous_const 1 (by intro x; norm_num)
  simp only [one_mul, integral_const, Measure.real_def, Measure.restrict_apply_univ,
    smul_eq_mul, mul_one] at hden
  have ht : Tendsto (fun t : ℝ≥0 => 2 * Real.pi * (t : ℝ)) atTop atTop :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop (by positivity)
  have ha : Tendsto (sourceHeatPrefactor n) atTop (𝓝 0) := by
    change Tendsto (fun t : ℝ≥0 => (2 * Real.pi * (t : ℝ)) ^ (-(n : ℝ) / 2)) atTop (𝓝 0)
    have hh := (tendsto_rpow_neg_atTop (div_pos (by exact_mod_cast hn) (by norm_num) :
      0 < (n : ℝ) / 2)).comp ht
    simpa only [sourceHeatPrefactor, neg_div, Function.comp_def] using hh
  have hh := ha.mul hden
  simp only [zero_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  exact (sourceHeatLaw_setMass n t ht I hm).symm

end ProSto.Gaussian
