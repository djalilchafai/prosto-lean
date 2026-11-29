import ProSto.Basics.StableUniversalityLacunarySupport
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Exact original-law probability of the strict low-atom event. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

lemma stableUniversalityLow_measurable (k : ℕ) :
    MeasurableSet {x : ℝ | |x|<stableUniversalityAtom k} :=
  measurableSet_lt continuous_abs.measurable measurable_const

lemma stableUniversalityLacunaryLaw_low_probability (k : ℕ) :
    stableUniversalityLacunaryLaw.real {x : ℝ | |x|<stableUniversalityAtom k}=1-stableUniversalityTail k := by
  let f : ℝ → ℝ := fun x => if |x|<stableUniversalityAtom k then 1 else 0
  have hm : Measurable f := measurable_const.piecewise (stableUniversalityLow_measurable k) measurable_const
  have hi : Integrable f stableUniversalityPositiveLaw := by
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    exact Eventually.of_forall (fun x => by dsimp [f]; split_ifs <;> norm_num)
  have he := stableUniversality_even_integral f hm hi (fun x => by dsimp [f];rw [abs_neg])
  have heL : (∫ x, f x ∂stableUniversalityLacunaryLaw)=
      stableUniversalityLacunaryLaw.real {x : ℝ | |x|<stableUniversalityAtom k} := by
    change (∫ x, ({x : ℝ | |x|<stableUniversalityAtom k}.indicator (fun _ => (1 : ℝ))) x ∂_)=_
    rw [integral_indicator_const (1 : ℝ) (stableUniversalityLow_measurable k)]
    simp
  rw [heL] at he
  calc
    _ = ∫ x, f x ∂stableUniversalityPositiveLaw := he
    _ = ∫ x, if x<stableUniversalityAtom k then (1 : ℝ) else 0 ∂stableUniversalityPositiveLaw := by
      apply integral_congr_ae
      filter_upwards [stableUniversalityPositiveLaw_nonneg] with x hx
      dsimp [f]
      rw [abs_of_nonneg hx]
    _ = _ := by
      rw [stableUniversalityPositiveLaw_integral_prefix]
      simp only [mul_one,stableUniversalityWeight_sum]
      ring

end ProSto.Basics
