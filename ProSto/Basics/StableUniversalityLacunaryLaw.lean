import ProSto.Basics.StableUniversalityLacunaryScales
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Geometric

/-! An explicit symmetric primitive probability law with lacunary atoms.
This module only constructs the law and its finite first moment. Its universal
stable-domain obstruction remains a separate proof obligation. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableUniversalityMass : ℕ → ℝ
  | 0 => 15/16
  | k+1 => stableUniversalityWeight k

def stableUniversalityPosition : ℕ → ℝ
  | 0 => 0
  | k+1 => stableUniversalityAtom k

lemma stableUniversalityMass_nonneg (n : ℕ) : 0 ≤ stableUniversalityMass n := by
  cases n with
  | zero => norm_num [stableUniversalityMass]
  | succ k => exact stableUniversalityWeight_nonneg k

lemma stableUniversalityMass_hasSum : HasSum stableUniversalityMass 1 := by
  have h := (hasSum_nat_add_iff 1 (f := stableUniversalityMass)).mp stableUniversalityWeight_hasSum
  norm_num [stableUniversalityMass] at h
  exact h

def stableUniversalityPositiveLaw : Measure ℝ :=
  Measure.sum (fun n => ENNReal.ofReal (stableUniversalityMass n) • Measure.dirac (stableUniversalityPosition n))

instance stableUniversalityPositiveLaw_probability : IsProbabilityMeasure stableUniversalityPositiveLaw :=
  stableUniversalityMass_hasSum.isProbabilityMeasure_sum_dirac stableUniversalityMass_nonneg

def stableUniversalityLacunaryLaw : Measure ℝ :=
  (1/2 : ℝ≥0) • stableUniversalityPositiveLaw+
    (1/2 : ℝ≥0) • stableUniversalityPositiveLaw.map (fun x : ℝ => -x)

instance stableUniversalityLacunaryLaw_probability : IsProbabilityMeasure stableUniversalityLacunaryLaw := by
  constructor
  have hm : stableUniversalityPositiveLaw.map (fun x : ℝ => -x) Set.univ=1 := by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
    simp
  simp only [stableUniversalityLacunaryLaw, Measure.add_apply, Measure.smul_apply, hm,
    measure_univ, smul_eq_mul, mul_one]
  rw [←add_smul]
  norm_num

lemma stableUniversalityPositiveLaw_integrable_id :
    Integrable (id : ℝ → ℝ) stableUniversalityPositiveLaw := by
  apply (integrable_sum_dirac_iff (fun _ => ENNReal.ofReal_ne_top)).mpr
  simp_rw [ENNReal.toReal_ofReal (stableUniversalityMass_nonneg _)]
  apply (summable_nat_add_iff 1).mp
  change Summable (fun k => stableUniversalityWeight k*‖stableUniversalityAtom k‖)
  apply Summable.of_nonneg_of_le (fun k => mul_nonneg (stableUniversalityWeight_nonneg k) (norm_nonneg _)) _
    stableUniversalityTail_atom_summable
  intro k
  rw [Real.norm_eq_abs,abs_of_pos (pow_pos (by norm_num) _)]
  unfold stableUniversalityWeight
  nlinarith [stableUniversalityTail_pos (k+1), show 0 < stableUniversalityAtom k from pow_pos (by norm_num) _]

lemma stableUniversalityNegativeLaw_integrable_id :
    Integrable (id : ℝ → ℝ) (stableUniversalityPositiveLaw.map (fun x : ℝ => -x)) := by
  apply (integrable_map_measure (by fun_prop) (by fun_prop)).mpr
  exact stableUniversalityPositiveLaw_integrable_id.neg

lemma stableUniversalityLacunaryLaw_integrable_id :
    Integrable (id : ℝ → ℝ) stableUniversalityLacunaryLaw :=
  stableUniversalityPositiveLaw_integrable_id.smul_measure_nnreal.add_measure
    stableUniversalityNegativeLaw_integrable_id.smul_measure_nnreal

lemma stableUniversalityLacunaryLaw_centered :
    (∫ x : ℝ, x ∂stableUniversalityLacunaryLaw)=0 := by
  have hip : Integrable (fun x : ℝ => x) ((1/2 : ℝ≥0) • stableUniversalityPositiveLaw) :=
    stableUniversalityPositiveLaw_integrable_id.smul_measure_nnreal
  have hin : Integrable (fun x : ℝ => x) ((1/2 : ℝ≥0) • stableUniversalityPositiveLaw.map (fun x : ℝ => -x)) :=
    stableUniversalityNegativeLaw_integrable_id.smul_measure_nnreal
  unfold stableUniversalityLacunaryLaw
  rw [integral_add_measure hip hin, integral_smul_nnreal_measure,integral_smul_nnreal_measure,
    integral_map (by fun_prop) (by fun_prop)]
  rw [show (fun x : ℝ => -x)=-(id : ℝ → ℝ) from rfl, integral_neg']
  simp only [NNReal.smul_def,smul_eq_mul]
  change (1/2 : ℝ)* (∫ x : ℝ, x ∂stableUniversalityPositiveLaw)+
    (1/2 : ℝ)* (-(∫ x : ℝ, x ∂stableUniversalityPositiveLaw))=0
  ring

end ProSto.Basics
