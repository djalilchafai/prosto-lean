import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.HasLaw
import Mathlib.Analysis.Real.OfDigits
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.Floor

/-! Actual input models for the representation problem in ch-rappels:70–75.
This file alone does not assert equivalence or universal realization of laws. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Basics

abbrev FairBitSequence := ℕ → Fin 2

def fairBitLaw : Measure (Fin 2) :=
  (1/2:ℝ≥0∞) • Measure.dirac 0 + (1/2:ℝ≥0∞) • Measure.dirac 1

instance fairBitLaw_probability : IsProbabilityMeasure fairBitLaw := by
  constructor
  norm_num [fairBitLaw,ENNReal.inv_two_add_inv_two]

def fairBitSequenceLaw : Measure FairBitSequence :=
  Measure.infinitePi (fun _ : ℕ => fairBitLaw)

instance fairBitSequenceLaw_probability : IsProbabilityMeasure fairBitSequenceLaw := by
  unfold fairBitSequenceLaw
  infer_instance

theorem fairBitSequenceLaw_coordinate (n : ℕ) :
    HasLaw (fun ω : FairBitSequence => ω n) fairBitLaw fairBitSequenceLaw :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => fairBitLaw) n).hasLaw

theorem fairBitSequenceLaw_independent :
    iIndepFun (fun n (ω : FairBitSequence) => ω n) fairBitSequenceLaw :=
  iIndepFun_infinitePi (X:=fun _ (b : Fin 2) => b) (fun _ => measurable_id)

def uniformUnitLaw : Measure ℝ := volume.restrict (Icc 0 1)

instance uniformUnitLaw_probability : IsProbabilityMeasure uniformUnitLaw := by
  constructor
  norm_num [uniformUnitLaw]

theorem uniformUnitLaw_singleton (x : ℝ) : uniformUnitLaw {x}=0 := by
  rw [uniformUnitLaw,Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null inter_subset_left (by simp)

theorem uniformUnitLaw_Iic (x : ℝ) : uniformUnitLaw (Iic x)=ENNReal.ofReal (min x 1) := by
  rw [uniformUnitLaw,Measure.restrict_apply measurableSet_Iic]
  have he : Iic x ∩ Icc (0:ℝ) 1=Icc 0 (min x 1) := by
    ext y
    simp only [mem_inter_iff,mem_Iic,mem_Icc,le_min_iff]
    tauto
  rw [he,Real.volume_Icc]
  simp

def fairBitsValue (ω : FairBitSequence) : ℝ := Real.ofDigits ω

def uniformBinaryDigits (x : ℝ) : FairBitSequence := Real.digits x 2

theorem fairBitsValue_measurable : Measurable fairBitsValue :=
  Real.continuous_ofDigits.measurable

theorem uniformBinaryDigits_measurable : Measurable uniformBinaryDigits := by
  apply measurable_pi_lambda
  intro n
  unfold uniformBinaryDigits Real.digits
  exact (measurable_of_countable (Fin.ofNat 2)).comp
    ((measurable_id.mul_const ((2:ℝ)^(n+1))).nat_floor)

theorem fairBitsValue_mem_unit (ω : FairBitSequence) : fairBitsValue ω ∈ Icc 0 1 :=
  ⟨Real.ofDigits_nonneg _,Real.ofDigits_le_one _⟩

theorem fairBitsValue_zero : fairBitsValue (fun _ => 0)=0 := by
  simp [fairBitsValue,Real.ofDigits,Real.ofDigitsTerm]

theorem fairBitsValue_one : fairBitsValue (fun _ => 1)=1 := by
  simpa [fairBitsValue] using (Real.ofDigits_const_last_eq_one 1)

theorem fairBitsValue_uniformBinaryDigits (x : ℝ) (hx : x ∈ Ico 0 1) :
    fairBitsValue (uniformBinaryDigits x)=x :=
  Real.ofDigits_digits (by norm_num) hx

end ProSto.Basics
