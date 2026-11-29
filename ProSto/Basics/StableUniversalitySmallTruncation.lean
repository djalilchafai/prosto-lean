import ProSto.Basics.StableUniversalityLacunarySupport
import Mathlib.MeasureTheory.Function.L2Space

/-! Actual strict small-atom truncation, its centering and its second moment.
All quantities are derived from the original explicit law. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableUniversalitySmall (k : ℕ) (x : ℝ) : ℝ :=
  if |x|<stableUniversalityAtom k then x else 0

lemma stableUniversalitySmall_measurable (k : ℕ) : Measurable (stableUniversalitySmall k) :=
  measurable_id.piecewise (measurableSet_lt continuous_abs.measurable measurable_const) measurable_const

lemma stableUniversalitySmall_bound (k : ℕ) (x : ℝ) :
    ‖stableUniversalitySmall k x‖≤stableUniversalityAtom k := by
  unfold stableUniversalitySmall
  split_ifs with h
  · exact (show |x|≤stableUniversalityAtom k from h.le)
  · simpa using (stableUniversalityAtom_pos k).le

lemma stableUniversalitySmall_memLp (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ) (p : ℝ≥0∞) :
    MemLp (stableUniversalitySmall k) p μ :=
  MemLp.of_bound (stableUniversalitySmall_measurable k).aestronglyMeasurable (stableUniversalityAtom k)
    (Eventually.of_forall (stableUniversalitySmall_bound k))

lemma stableUniversalitySmall_neg (k : ℕ) (x : ℝ) :
    stableUniversalitySmall k (-x)= -stableUniversalitySmall k x := by
  simp only [stableUniversalitySmall,abs_neg]
  split_ifs <;> simp

lemma stableUniversalitySmall_centered (k : ℕ) :
    (∫ x, stableUniversalitySmall k x ∂stableUniversalityLacunaryLaw)=0 := by
  have hi : Integrable (stableUniversalitySmall k) stableUniversalityPositiveLaw :=
    (stableUniversalitySmall_memLp _ k 1).integrable (by norm_num)
  have hn : Integrable (stableUniversalitySmall k) (stableUniversalityPositiveLaw.map (fun x : ℝ => -x)) := by
    apply (integrable_map_measure (stableUniversalitySmall_measurable k).aestronglyMeasurable (by fun_prop)).mpr
    simpa only [Function.comp_def,stableUniversalitySmall_neg,Pi.neg_def] using hi.neg
  rw [stableUniversalityLacunaryLaw,integral_add_measure hi.smul_measure_nnreal hn.smul_measure_nnreal,
    integral_smul_nnreal_measure,integral_smul_nnreal_measure,
    integral_map (by fun_prop) (stableUniversalitySmall_measurable k).aestronglyMeasurable]
  simp only [stableUniversalitySmall_neg,integral_neg,NNReal.smul_def,smul_eq_mul]
  change (1/2 : ℝ)*(∫ x, stableUniversalitySmall k x ∂stableUniversalityPositiveLaw)+
    (1/2 : ℝ)*(-(∫ x, stableUniversalitySmall k x ∂stableUniversalityPositiveLaw))=0
  ring

lemma stableUniversalitySmall_second_moment (k : ℕ) :
    (∫ x, (stableUniversalitySmall k x)^2 ∂stableUniversalityLacunaryLaw)=
      ∑ j ∈ Finset.range k, stableUniversalityWeight j*stableUniversalityAtom j^2 := by
  rw [stableUniversality_even_integral _ ((stableUniversalitySmall_measurable k).pow_const 2)
    (stableUniversalitySmall_memLp stableUniversalityPositiveLaw k 2).integrable_sq
    (fun x => by rw [stableUniversalitySmall_neg,neg_sq])]
  calc
    _ = ∫ x, if x<stableUniversalityAtom k then x^2 else 0 ∂stableUniversalityPositiveLaw := by
      apply integral_congr_ae
      filter_upwards [stableUniversalityPositiveLaw_nonneg] with x hx
      simp only [stableUniversalitySmall,abs_of_nonneg hx]
      split_ifs <;> simp
    _ = _ := by rw [stableUniversalityPositiveLaw_integral_prefix];simp

end ProSto.Basics
