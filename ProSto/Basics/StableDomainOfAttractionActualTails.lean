import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Actual one-sided and absolute tails of a real probability law. No
asymptotic distribution, characteristic-function limit, density or extra
moment is supplied as a premise. These are prerequisites for the corrected
stable-domain companion to `ch-brownien.tex:194–197`, not the stable CLT. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

def stableDomainPositiveTail (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real (Ioi x)
def stableDomainNegativeTail (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real (Iio (-x))
def stableDomainAbsoluteTail (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real {y : ℝ | x < |y|}

theorem stableDomain_positive_tail_nonneg (μ : Measure ℝ) (x : ℝ) :
    0 ≤ stableDomainPositiveTail μ x := ENNReal.toReal_nonneg

theorem stableDomain_negative_tail_nonneg (μ : Measure ℝ) (x : ℝ) :
    0 ≤ stableDomainNegativeTail μ x := ENNReal.toReal_nonneg

theorem stableDomain_absolute_tail_nonneg (μ : Measure ℝ) (x : ℝ) :
    0 ≤ stableDomainAbsoluteTail μ x := ENNReal.toReal_nonneg

theorem stableDomain_absolute_tail_split (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) (hx : 0 ≤ x) :
    stableDomainAbsoluteTail μ x = stableDomainPositiveTail μ x+stableDomainNegativeTail μ x := by
  have he : {y : ℝ | x < |y|} = Ioi x ∪ Iio (-x) := by
    ext y
    simp only [mem_ofPred_eq,mem_union,mem_Ioi,mem_Iio]
    rw [lt_abs]
    constructor <;> intro h <;> rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hd : Disjoint (Ioi x) (Iio (-x)) := by
    apply Set.disjoint_left.mpr
    intro y hy hz
    change x < y at hy
    change y < -x at hz
    linarith
  unfold stableDomainAbsoluteTail stableDomainPositiveTail stableDomainNegativeTail
  rw [he,measureReal_def,measureReal_def,measureReal_def,
    measure_union hd measurableSet_Iio,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]

theorem stableDomain_positive_tail_le_absolute (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) (hx : 0 ≤ x) : stableDomainPositiveTail μ x ≤ stableDomainAbsoluteTail μ x := by
  rw [stableDomain_absolute_tail_split μ x hx]
  exact le_add_of_nonneg_right (stableDomain_negative_tail_nonneg μ x)

theorem stableDomain_negative_tail_le_absolute (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) (hx : 0 ≤ x) : stableDomainNegativeTail μ x ≤ stableDomainAbsoluteTail μ x := by
  rw [stableDomain_absolute_tail_split μ x hx]
  exact le_add_of_nonneg_left (stableDomain_positive_tail_nonneg μ x)

end ProSto.Basics
